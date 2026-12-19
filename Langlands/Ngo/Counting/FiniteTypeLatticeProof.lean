import Langlands.Ngo.Counting.FiniteTypeLattice
import Langlands.Ngo.Counting.LatticeTraceProof
import Langlands.Ngo.Counting.LatticeComparisonProof
import Langlands.Ngo.Counting.FiniteTypeTraceProof

/-! # Character traces for lattice quotients of finite type -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint Langlands.GroupTheory Langlands.GroupoidCardinality
open Langlands.AlgebraicGeometry.PointTopology

universe u v w

namespace FiniteTypeLattice

section Groups

private theorem map_pow_apply {P Q : Type*} [Group P] [Group Q] {σ : MulAut P} {ρ : MulAut Q}
    (f : P →* Q) (h : ∀ x, f (σ x) = ρ (f x)) (n : ℕ) (x : P) :
    f ((σ ^ n) x) = (ρ ^ n) (f x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', pow_succ', MulAut.mul_apply, MulAut.mul_apply, h, ih]

private theorem inv_pow {P D : Type*} [Group P] [Group D] {σ : MulAut P}
    (χ : P →* D) (h : ∀ x, χ (σ x) = χ x) (n : ℕ) (x : P) : χ ((σ ^ n) x) = χ x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', MulAut.mul_apply, h, ih]

/-- A homomorphism killing the kernel of a surjection factors through it. -/
private theorem lift {P Q D : Type*} [Group P] [Group Q] [Group D] (f : P →* Q)
    (hf : Function.Surjective f) (χ : P →* D) (hk : f.ker ≤ χ.ker) :
    ∃ ξ : Q →* D, ξ.comp f = χ :=
  ⟨f.liftOfSurjective hf ⟨χ, hk⟩, f.liftOfRightInverse_comp _ (Function.rightInverse_surjInv hf) _⟩

/-- A point in the quotient neutral kernel lifts uniquely to the neutral kernel.
Correct any lift by a lattice element with the same component. -/
private theorem neutral_card {P Q B C : Type*} [CommGroup P] [CommGroup Q]
    [CommGroup B] [CommGroup C] (c : P →* B) (d : Q →* C) (σ : MulAut P) (τ : MulAut Q)
    (f : P →* Q) (hf : Function.Surjective f) (he : ∀ x, f (σ x) = τ (f x))
    (hc : ∀ x, c x = 1 → c (σ x) = 1) (L : Subgroup P) (hk : f.ker = L)
    (hL : Function.Injective (c.comp L.subtype)) (r : B →* C) (hr : r.ker = L.map c)
    (hcomm : ∀ x, r (c x) = d (f x)) :
    Nat.card (FixedKernel c σ) = Nat.card (FixedKernel d τ) := by
  have inj (x y : P) (hx : c x = 1) (hy : c y = 1) (h : f x = f y) : x = y := by
    have mem : x / y ∈ L := by rw [← hk, MonoidHom.mem_ker, map_div, h, div_self']
    have hxy : (⟨x / y, mem⟩ : L) = 1 := by
      apply hL
      change c (x / y) = c 1
      rw [map_div, hx, hy, div_self', map_one]
    exact div_eq_one.mp (congrArg Subtype.val hxy)
  let F : FixedKernel c σ → FixedKernel d τ := fun x =>
    ⟨f x.val, by rw [← hcomm, x.property.1, map_one], by rw [← he, x.property.2]⟩
  refine Nat.card_congr (Equiv.ofBijective F ⟨?_, ?_⟩)
  · exact fun x y h => Subtype.ext (inj _ _ x.property.1 y.property.1 (congrArg Subtype.val h))
  intro y
  obtain ⟨x, hx⟩ := hf y.val
  have mem : c x ∈ L.map c := by rw [← hr, MonoidHom.mem_ker, hcomm, hx, y.property.1]
  obtain ⟨l, hl, hcl⟩ := mem
  have hfl : f l = 1 := MonoidHom.mem_ker.mp (hk.symm ▸ hl)
  have hn : c (x / l) = 1 := by rw [map_div, hcl, div_self']
  have hfx : f (x / l) = y.val := by rw [map_div, hx, hfl, div_one]
  have hs : σ (x / l) = x / l := inj _ _ (hc _ hn) hn (by rw [he, hfx, y.property.2])
  exact ⟨⟨x / l, hn, hs⟩, Subtype.ext hfx⟩

/-- In degree one the twist groupoid and the fixed kernel only depend on the
Frobenius maps, so a power equal to the map itself gives the same normalized mass. -/
private theorem degree_one {P : Type u} [CommGroup P] {M : Type v} [MulAction P M]
    {B : Type*} [Group B] (c : P →* B) (σ σ' : P ≃* P) (τ τ' : M ≃ M)
    (he : ∀ h m, τ (h • m) = σ h • τ m) (he' : ∀ h m, τ' (h • m) = σ' h • τ' m)
    (hσ : σ' = σ) (hτ : τ' = τ) {K : Type w} [Field K] (χ : P →* Kˣ)
    (hχ : ∀ h, χ (σ h) = χ h) (hχ' : ∀ h, χ (σ' h) = χ h)
    (h' : IsFinite (TwistedGroupoid σ' τ' he')) (h : IsFinite (TwistedGroupoid σ τ he)) :
    (Nat.card (FixedKernel c σ') : K) * weightedCard h' (twistWeight σ' τ' he' χ hχ') =
      (Nat.card (FixedKernel c σ) : K) * weightedCard h (twistWeight σ τ he χ hχ) := by
  subst hσ hτ
  rfl

private theorem finite_one {P : Type u} [CommGroup P] {M : Type v} [MulAction P M]
    (σ σ' : P ≃* P) (τ τ' : M ≃ M)
    (he : ∀ h m, τ (h • m) = σ h • τ m) (he' : ∀ h m, τ' (h • m) = σ' h • τ' m)
    (hσ : σ' = σ) (hτ : τ' = τ) (h' : IsFinite (TwistedGroupoid σ' τ' he')) :
    IsFinite (TwistedGroupoid σ τ he) := by
  subst hσ hτ
  exact h'

end Groups

section Transport

variable (k : Type u) [Field k] [Finite k]
    (G : CommGroupScheme (Spec (.of k))) [LocallyOfFiniteType G.X.hom]
    [Group.FG (componentGroup k G)] (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom]
    (a : SchemeAction G.toGrp X) (Q : CommGroupScheme (Spec (.of k)))
    [LocallyOfFiniteType Q.X.hom] [QuasiCompact Q.X.hom] (L : DiscreteSubgroup k G)
    (q : G.toGrp ⟶ Q.toGrp) (Y : Over (Spec (.of k))) (π : X ⟶ Y)

omit [LocallyOfFiniteType G.X.hom] [Group.FG (componentGroup k G)]
  [LocallyOfFiniteType Q.X.hom] [QuasiCompact Q.X.hom] in
private theorem projection_frob (x : geometricPoints k G) :
    geometricHom k G Q q (geometricFrobeniusOnPoints k G.toGrp x) =
      geometricFrobeniusOnPoints k Q.toGrp (geometricHom k G Q q x) :=
  Category.assoc (ringTestMap k (FiniteField.geometricFrobenius k
    (AlgebraicClosure k)).toAlgHom) x q.hom.hom

private theorem fixed_neutral (hq : IsGroupQuotient L q) (n : ℕ) :
    Nat.card (FixedKernel (componentProjection k G) (geometricFrobeniusOnPoints k G.toGrp ^ n)) =
      Nat.card (FixedKernel (componentProjection k Q) (geometricFrobeniusOnPoints k Q.toGrp ^ n)) := by
  let c := componentProjection k G
  let σ := geometricFrobeniusOnPoints k G.toGrp
  let f := geometricHom k G Q q
  obtain ⟨-, -, hf, hk, -, ⟨r, -, hr, hcomm⟩, hL⟩ := latticeGroup k G L Q q hq
  obtain ⟨hc, -, _, ρ, -, hρ, -⟩ := pointComponents k G
  let s := ρ (FiniteField.geometricFrobenius k (AlgebraicClosure k))
  have eqv : ∀ g, c (σ g) = s (c g) := hρ _
  have ht := (neutralPoint k G).2.2.1
  have hi := ((componentLattice.{u, u, 0} _ _ σ s c hc eqv ht).2 L.points
    (hL.mp ‹QuasiCompact Q.X.hom›)).2.1
  exact neutral_card c _ _ _ f hf (map_pow_apply f (projection_frob k G Q q) n)
    (fun x hx => by rw [map_pow_apply c eqv, hx, map_one]) L.points hk hi r hr hcomm

/-- Projection through the lattice gives an equivalence for every Frobenius power. -/
private theorem project_mass (hq : IsGroupQuotient L q)
    (ha : HasQuasiCompactGeometricStabilizers k G a) (hπ : IsOrbitQuotient L a π)
    (b : SchemeAction Q.toGrp Y) (hb : IsActionMap a b q π)
    (n : ℕ) (hf : IsFinite (DegreeTwists k Q b n)) :
    ∃ h : IsFinite (DegreeTwists k G a n),
      ∀ (K : Type v) [Field K] [CharZero K] (χ : geometricPoints k Q →* Kˣ)
        (hχ : ∀ g, χ (geometricFrobeniusOnPoints k Q.toGrp g) = χ g)
        (hχ' : ∀ g, (χ.comp (geometricHom k G Q q)) (geometricFrobeniusOnPoints k G.toGrp g) =
          (χ.comp (geometricHom k G Q q)) g),
        degreeMass k G a (χ.comp (geometricHom k G Q q)) hχ' n h = degreeMass k Q b χ hχ n hf := by
  let := geometricAction k G a
  let := geometricAction k Q b
  let f := geometricHom k G Q q
  let j := geometricMap k π
  let τ : Equiv.Perm _ := pointFrobenius k X
  let τ' : Equiv.Perm _ := pointFrobenius k Y
  have commute (x) : j (τ x) = τ' (j x) := Category.assoc
    (ringTestMap k (FiniteField.geometricFrobenius k (AlgebraicClosure k)).toAlgHom) x π
  have commute_pow (i : ℕ) (x) : j ((τ ^ i) x) = (τ' ^ i) (j x) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, commute, ih]
  obtain ⟨-, -, hf', hk, -⟩ := latticeGroup k G L Q q hq
  obtain ⟨-, -, hj, hfib⟩ := (latticeOrbit k G L X a ha).2 Y π hπ
  have fibres (x y) (h : j x = j y) : ∃! g, f g = 1 ∧ g • x = y := by
    obtain ⟨d, hd, hu⟩ := (hfib x y).mp h
    have mem (g) : f g = 1 ↔ g ∈ L.points := by rw [← MonoidHom.mem_ker, hk]
    refine ⟨d.val, ⟨(mem _).mpr d.property, hd⟩, ?_⟩
    rintro g ⟨hg, hx⟩
    exact congrArg Subtype.val (hu ⟨g, (mem _).mp hg⟩ hx)
  obtain ⟨_, -, -, mass⟩ := freeQuotient.{u, u, u, u, v}
    _ _ _ _ (degreeAction k G a n) _ _ _ _ (degreeAction k Q b n)
    f j hf' hj (map_pow_apply f (projection_frob k G Q q) n) (commute_pow n)
    (fun g x => hb _ g x) fibres
  obtain ⟨h, hm⟩ := mass hf
  refine ⟨h, ?_⟩
  intro K _ _ χ hχ hχ'
  obtain ⟨_, hcard⟩ := hm K χ (inv_pow χ hχ n)
  exact congrArg₂ (· * ·) (congrArg (Nat.cast : ℕ → K) (fixed_neutral k G Q L q hq n)) hcard

end Transport

/-- A ring homomorphism of coefficient fields carries the normalized mass of a
character to the normalized mass of its image. -/
private theorem mass_map (k : Type u) [Field k] [Finite k] (G : CommGroupScheme (Spec (.of k)))
    [LocallyOfFiniteType G.X.hom] {X : Over (Spec (.of k))} (a : SchemeAction G.toGrp X)
    {K : Type v} [Field K] {K' : Type w} [Field K'] (e : K →+* K')
    (ψ : geometricPoints k G →* Kˣ)
    (hψ : ∀ p, ψ (geometricFrobeniusOnPoints k G.toGrp p) = ψ p)
    (χ : geometricPoints k G →* K'ˣ)
    (hχ : ∀ p, χ (geometricFrobeniusOnPoints k G.toGrp p) = χ p)
    (he : ∀ p, (χ p : K') = e (ψ p)) (n : ℕ) (hf : IsFinite (DegreeTwists k G a n)) :
    degreeMass k G a χ hχ n hf = e (degreeMass k G a ψ hψ n hf) := by
  have hc : χ = (Units.map e.toMonoidHom).comp ψ := MonoidHom.ext fun p => Units.ext (he p)
  subst hc
  unfold degreeMass
  rw [map_mul, map_natCast, presentation.{u, u, 0, v, w}.2 _ hf _ _ e]
  rfl

end FiniteTypeLattice

open FiniteTypeLattice

/-- The trace formula on a represented lattice quotient of finite type, given the
character trace formula for finite type schemes. -/
theorem finiteTypeLattice_of_finiteTypeTrace (hT : FiniteTypeTraceStatement.{u}) :
    FiniteTypeLatticeStatement.{u, v} := by
  intro ℓ _ k _ _ _ _ _ _ E hE hloc G Q _ _ _ _ L q hq X Y _ _ _ a π ha hπ
  let := geometricAction k G a
  let σ := geometricFrobeniusOnPoints k G.toGrp
  let σQ := geometricFrobeniusOnPoints k Q.toGrp
  let d := componentProjection k Q
  let f := geometricHom k G Q q
  obtain ⟨-, -, hfs, hker, -⟩ := latticeGroup k G L Q q hq
  obtain ⟨b, hb, -⟩ := latticeAction.{u, 0} k G Q L q hq X Y a π ha hπ
  let := geometricAction k Q b
  obtain ⟨⟨hfQ, hformula⟩, -⟩ := hT ℓ k E hE hloc Q Y (a := b)
  have transfer (n : ℕ) (hn : 0 < n) :=
    project_mass.{u, 0} k G X a Q L q Y π hq ha hπ b hb n (hfQ n hn)
  choose hf hm using transfer
  have clauseA : ∀ (K : Type v) [Field K] (eK : PadicAlgCl ℓ ≃+* K)
      (χ : geometricPoints k G →* Kˣ) (hχ : ∀ p, χ (σ p) = χ p),
      (∀ g ∈ L.points, χ g = 1) →
      ∃ ξ : componentGroup k Q →* (PadicAlgCl ℓ)ˣ,
        (∀ y, ξ (d (σQ y)) = ξ (d y)) ∧
        (∀ g, eK (ξ (d (f g)) : PadicAlgCl ℓ) = (χ g : K)) ∧
        ∃ F : E.CharacterOperators Q b (ξ.comp d),
          E.IsCharacterFrobenius Q b (ξ.comp d) F ∧
          ∀ (n : ℕ) (hn : 0 < n), degreeMass k G a χ hχ n (hf n hn) =
            eK (E.degreeCharacterTrace Q b (ξ.comp d) F n) := by
    intro K _ eK χ hχ hL
    let χ0 := (Units.map eK.symm.toRingHom.toMonoidHom).comp χ
    have hk0 : f.ker ≤ χ0.ker := by
      intro g hg
      rw [hker] at hg
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, hL g hg, map_one]
    obtain ⟨χQ, hχQ⟩ := lift f hfs χ0 hk0
    have hχQf (g) : χQ (f g) = χ0 g := DFunLike.congr_fun hχQ g
    have invQ (y) : χQ (σQ y) = χQ y := by
      obtain ⟨g, rfl⟩ := hfs y
      rw [← projection_frob k G Q q, hχQf, hχQf, MonoidHom.comp_apply, MonoidHom.comp_apply, hχ]
    obtain ⟨-, -, -, hLang, -⟩ := neutralPoint k Q
    obtain ⟨hd, -⟩ := pointComponents k Q
    have hkd : d.ker ≤ χQ.ker := by
      intro x hx
      obtain ⟨g, -, rfl⟩ := hLang x hx
      exact MonoidHom.mem_ker.mpr (by rw [map_mul, map_inv, invQ, mul_inv_cancel])
    obtain ⟨ξ, hξ⟩ := lift d hd χQ hkd
    have hξd (y) : ξ (d y) = χQ y := DFunLike.congr_fun hξ y
    have hinv (y) : ξ (d (σQ y)) = ξ (d y) := by rw [hξd, hξd, invQ]
    have hval (g) : eK (ξ (d (f g)) : PadicAlgCl ℓ) = (χ g : K) := by
      rw [hξd, hχQf]
      exact eK.apply_symm_apply _
    have hinv' (g) : ((ξ.comp d).comp f) (σ g) = ((ξ.comp d).comp f) g := by
      change ξ (d (f (σ g))) = ξ (d (f g))
      rw [projection_frob k G Q q, hinv]
    obtain ⟨F, hF, htr⟩ := hformula ξ hinv
    refine ⟨ξ, hinv, hval, F, hF, fun n hn => ?_⟩
    rw [← htr n hn, ← hm n hn (PadicAlgCl ℓ) (ξ.comp d) hinv hinv']
    exact mass_map k G a eK.toRingHom _ hinv' χ hχ (fun g => (hval g).symm) n (hf n hn)
  obtain ⟨cl, hcl, hweight⟩ := twistedClass.{u, u, v} (geometricPoints k G)
    (RingPoint k X (AlgebraicClosure k)) σ (pointFrobenius k X) (geometricAction_frobenius k G a)
    (fun x => ((finiteFieldPoint k X).2.1 x).2) (fun x => (geometricStabilizer k G X a ha x).2.1)
  have hS : IsFinite (SchemeTwists k G a) :=
    finite_one _ _ _ _ _ (degreeAction k G a 1) (pow_one σ) (pow_one _) (hf 1 Nat.one_pos)
  refine ⟨b, hf, hb, clauseA, hS, cl, hcl, ?_⟩
  intro K _ eK κ χ hext hL
  obtain ⟨hχ, hw⟩ := hweight K κ χ hext
  obtain ⟨ξ, h1, h2, F, hF, htr⟩ := clauseA K eK (χ.comp (twistClass σ)) hχ hL
  refine ⟨ξ, ⟨h1, h2⟩, F, hF, ?_⟩
  rw [← hw, ← htr 1 Nat.one_pos]
  exact (degree_one (componentProjection k G) _ _ _ _ _ (degreeAction k G a 1) (pow_one σ)
    (pow_one _) _ hχ _ (hf 1 Nat.one_pos) hS).symm

/-- The trace formula on a represented lattice quotient of finite type. -/
theorem finiteTypeLattice : FiniteTypeLatticeStatement.{u, v} :=
  finiteTypeLattice_of_finiteTypeTrace finiteTypeTrace

end Langlands.Ngo.Counting
