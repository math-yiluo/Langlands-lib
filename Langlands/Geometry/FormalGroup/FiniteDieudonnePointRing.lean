import Langlands.Geometry.FormalGroup.FiniteDieudonnePointTail
import Mathlib.Algebra.MvPolynomial.Eval

/-! # The coordinate algebra representing covector-valued points -/

noncomputable section

namespace Langlands.FiniteDieudonneModule

open WittCovector MvPolynomial

universe u

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]
  (M : FiniteDieudonneModule p k) {B C : Type u} [CommRing B] [Algebra k B] [CharP B p]
  [CommRing C] [Algebra k C] [CharP C p]

/-- The relations satisfied by initial entries in all test algebras. -/
def pointRelations : Ideal (MvPolynomial M.X k) where
  carrier := {P | ∀ (R : Type u) [CommRing R] [Algebra k R] [CharP R p] (g : M.points R),
    aeval (entry g) P = 0}
  zero_mem' := fun _ _ _ _ _ => map_zero _
  add_mem' := by
    intro x y hx hy R _ _ _ g
    rw [map_add, hx R g, hy R g, add_zero]
  smul_mem' := by
    intro a x hx R _ _ _ g
    rw [smul_eq_mul, map_mul, hx R g, mul_zero]

/-- Coordinate algebra for the functor of intertwining maps to full covectors. -/
abbrev PointRing := MvPolynomial M.X k ⧸ M.pointRelations

/-- Coordinate indexed by an element of the module. -/
def coord (x : M.X) : M.PointRing := Ideal.Quotient.mk M.pointRelations (MvPolynomial.X x)

variable {M}

/-- Evaluation of coordinates at a point. -/
def specialize (g : M.points B) : M.PointRing →ₐ[k] B :=
  Ideal.Quotient.liftₐ _ (aeval (entry g)) (fun _ hx => hx B g)

@[simp] theorem specialize_coord (g : M.points B) (x : M.X) :
    specialize g (M.coord x) = entry g x := aeval_X (R := k) (entry g) x

omit [CharP B p] in
theorem pointRing_ext {f h : M.PointRing →ₐ[k] B}
    (he : ∀ x, f (M.coord x) = h (M.coord x)) : f = h := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  exact he

theorem specialize_ext {x y : M.PointRing}
    (h : ∀ (R : Type u) [CommRing R] [Algebra k R] [CharP R p] (g : M.points R),
      specialize g x = specialize g y) : x = y := by
  obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨Q,rfl⟩ := Ideal.Quotient.mk_surjective y
  apply Ideal.Quotient.eq.mpr
  intro R _ _ _ g
  rw [map_sub, sub_eq_zero]
  exact h R g

variable (M)

instance pointRingNontrivial : Nontrivial M.PointRing :=
  (specialize (0 : M.points k)).toRingHom.domain_nontrivial

instance pointRingCharP : CharP M.PointRing p :=
  charP_of_injective_algebraMap (algebraMap k _).injective p

private theorem universal_tail (x : M.X) :
    ∃ T : TailBound M.PointRing, T.Contains (fun i => M.coord (M.V^[i] x)) := by
  obtain ⟨n,e,h⟩ := M.uniform_tail
  let I := Ideal.span (M.coord '' (M.vImage n : Set M.X))
  have he : I^(e+1) = ⊥ := by
    apply le_antisymm _ bot_le
    intro z hz
    change z = 0
    apply specialize_ext
    intro R _ _ _ g
    rw [map_zero]
    have hl : I.map (specialize g) ≤ tailIdeal g n := by
      apply Ideal.map_le_iff_le_comap.mpr
      apply Ideal.span_le.mpr
      rintro _ ⟨y,hy,rfl⟩
      change specialize g (M.coord y) ∈ tailIdeal g n
      rw [specialize_coord]
      exact coeff_mem_tailIdeal g hy 0
    have hz' := Ideal.mem_map_of_mem (specialize g) hz
    rw [Ideal.map_pow] at hz'
    exact ((Ideal.pow_right_mono hl _).trans (h R g).le) hz'
  refine ⟨⟨I,n,e,he⟩,fun i hi => ?_⟩
  change n ≤ i at hi
  refine Ideal.subset_span ⟨M.V^[i] x, (mem_vImage _ _).mpr ⟨M.V^[i-n] x, ?_⟩,rfl⟩
  rw [← Function.iterate_add_apply, Nat.add_sub_of_le hi]

/-- The covector with coordinates given by successive Verschiebung iterates. -/
def universalCovector (x : M.X) : Full p M.PointRing :=
  ⟨fun i => M.coord (M.V^[i] x), M.universal_tail x⟩

variable {M}

@[simp] theorem specialize_universalCovector (g : M.points B) (x : M.X) :
    Full.map (specialize g) (M.universalCovector x) = g.val x := by
  apply Full.ext
  intro i
  change specialize g (M.coord (M.V^[i] x)) = _
  rw [specialize_coord, entry_V_iterate]

private theorem covector_ext {x y : Full p M.PointRing}
    (h : ∀ (R : Type u) [CommRing R] [Algebra k R] [CharP R p] (g : M.points R),
      Full.map (specialize g) x = Full.map (specialize g) y) : x = y := by
  apply Full.ext
  intro i
  apply specialize_ext
  intro R _ _ _ g
  exact congrArg (fun z : Full p R => z.coeff i) (h R g)

variable (M)

/-- Universal intertwining map into covectors of the coordinate ring. -/
def universalPoint : M.points M.PointRing := by
  let f : M.X →ₗ[WittVector p k] Full p M.PointRing :=
    { toFun := M.universalCovector
      map_add' := by
        intro x y
        apply covector_ext
        intro R _ _ _ g
        simp only [map_add, specialize_universalCovector]
      map_smul' := by
        intro a x
        apply covector_ext
        intro R _ _ _ g
        simp only [map_smul, specialize_universalCovector, RingHom.id_apply] }
  refine ⟨f,fun x => ?_,fun x => ?_⟩
  · change M.universalCovector (M.F x) = Full.frobenius (k := k) (M.universalCovector x)
    apply covector_ext
    intro R _ _ _ g
    rw [Full.map_frobenius, specialize_universalCovector, specialize_universalCovector, g.property.1]
  · change M.universalCovector (M.V x) = Full.verschiebung (k := k) (M.universalCovector x)
    apply covector_ext
    intro R _ _ _ g
    rw [Full.map_verschiebung, specialize_universalCovector, specialize_universalCovector, g.property.2]

@[simp] theorem entry_universalPoint (x : M.X) : entry M.universalPoint x = M.coord x := rfl

/-- Functoriality of points in the test algebra. -/
def mapPoint (f : B →ₐ[k] C) : M.points B →+ M.points C where
  toFun g := ⟨(Full.map f).comp g.val,
    fun x => by rw [LinearMap.comp_apply, g.property.1, Full.map_frobenius]; rfl,
    fun x => by rw [LinearMap.comp_apply, g.property.2, Full.map_verschiebung]; rfl⟩
  map_zero' := by apply Subtype.ext; ext; simp
  map_add' := by intros; apply Subtype.ext; ext; simp

@[simp] theorem entry_mapPoint (f : B →ₐ[k] C) (g : M.points B) (x : M.X) :
    entry (M.mapPoint f g) x = f (entry g x) := rfl

/-- Representability by the point ring. -/
def pointEquiv : (M.PointRing →ₐ[k] B) ≃ M.points B where
  toFun f := M.mapPoint f M.universalPoint
  invFun := specialize
  left_inv f := by apply pointRing_ext; intro x; simp
  right_inv g := by
    apply Subtype.ext
    apply LinearMap.ext
    exact specialize_universalCovector g

variable {M}

theorem entry_ext {g h : M.points B} (he : ∀ x, entry g x = entry h x) : g = h := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  apply Full.ext
  intro i
  rw [← entry_V_iterate, ← entry_V_iterate, he]

@[simp] theorem mapPoint_id (g : M.points B) : M.mapPoint (AlgHom.id k B) g = g :=
  entry_ext (fun _ => rfl)

@[simp] theorem mapPoint_comp {D : Type u} [CommRing D] [Algebra k D] [CharP D p]
    (f : B →ₐ[k] C) (h : C →ₐ[k] D) (g : M.points B) :
    M.mapPoint (h.comp f) g = M.mapPoint h (M.mapPoint f g) := entry_ext (fun _ => rfl)

@[simp] theorem mapPoint_specialize (g : M.points B) :
    M.mapPoint (specialize g) M.universalPoint = g := M.pointEquiv.apply_symm_apply g

theorem adjoin_coord (M : FiniteDieudonneModule p k) :
    Algebra.adjoin k (Set.range M.coord) = ⊤ := by
  let S := Algebra.adjoin k (Set.range M.coord)
  let f : M.X → S := fun x => ⟨M.coord x, Algebra.subset_adjoin (Set.mem_range_self x)⟩
  have he : S.val.comp (aeval f) = Ideal.Quotient.mkₐ k M.pointRelations := by
    apply MvPolynomial.algHom_ext
    intro x
    rw [AlgHom.comp_apply, aeval_X]
    rfl
  apply top_unique
  intro z _
  obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective z
  change (Ideal.Quotient.mkₐ k M.pointRelations) P ∈ S
  rw [← he]
  exact (aeval f P).property

end Langlands.FiniteDieudonneModule
