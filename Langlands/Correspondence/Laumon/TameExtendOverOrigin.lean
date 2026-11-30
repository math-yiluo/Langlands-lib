import Langlands.Correspondence.Laumon.ExtendOverOrigin
import Langlands.Correspondence.Laumon.EndInertiaBridge
import Langlands.Correspondence.Laumon.EndTameGalois
import Langlands.Correspondence.Laumon.KummerConstantFibre
import Langlands.Correspondence.Laumon.FiberAutomorphismTransport
import Langlands.Correspondence.Laumon.WildLevelComparison
import Langlands.Correspondence.Laumon.ProPCoverEquivalence
import WeilConjectures.AlgebraicGeometry.FundamentalGroup.DenseOpen

/-!
# Tame covers with `p`-group monodromy above a Kummer level extend over the origin

Let `k` be a finite field of characteristic `p`, `k'` a finite separable extension, `n ≥ 1` an
integer invertible in `k'`, `e` an end and `q = kummerConstantMap k k' n e : 𝔾_m,k' → 𝔾_m,k`
the Kummer and constant-extension map, under which the geometric point of `𝔾_m,k'` given by an
`n`-th root of the uniformizer of the end field lies over the geometric point of the end
`e.opposite` (`gmEndPoint_opposite_eq`). The main theorem
(`exists_hasPGroupMonodromy_fiberKernel_pullback_eq`) gives extensions to the affine line of the
kind that characterizes special coverings in Katz (1986), Lemma (1.3.2), conditions 4) and 8),
pp. 74–75: if a finite étale cover `E` of `𝔾_m,k` is tame at `e.opposite` and `q^* E` has
`p`-group monodromy, there is a finite étale cover of `Spec k'[X]` with `p`-group monodromy whose
restriction to `𝔾_m,k'` has the same monodromy kernel as `q^* E`. The reason is that the inertia
at the origin acts on `q^* E` through a group that is at once of order prime to `p` and a
`p`-group.

The module also contains the general facts used: a connected object with a given fibre kernel in
a Galois category (`exists_isConnected_fiberKernel_eq`), independence of `p`-group monodromy from
the base point (`hasPGroupMonodromy_of_hasPGroupMonodromy`), surjectivity of
`π₁(U) → π₁(X)` for a connected open `U` of a connected, regular, locally noetherian scheme `X`
in terms of `pullbackPathHom` (`pullbackPathHom_surjective_of_isOpenImmersion`), and the
automorphism of a
fibre functor attached to a field automorphism fixing the geometric point
(`fiberAutOfRingEquiv`).
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry PreGaloisCategory Langlands.CategoryTheory.Galois
  Polynomial

namespace Langlands.CategoryTheory.Galois

/-- Coprime powers: if `g ^ a` and `g ^ b` lie in a subgroup `H` and `a`, `b` are coprime, then
`g` lies in `H`. -/
theorem mem_of_pow_mem_of_coprime {G : Type*} [Group G] (H : Subgroup G) {g : G}
    {a b : ℕ} (hab : Nat.Coprime a b) (ha : g ^ a ∈ H) (hb : g ^ b ∈ H) : g ∈ H := by
  have h := Nat.Coprime.gcd_eq_one hab
  have h1 : (g ^ (a : ℤ)) ^ Nat.gcdA a b * (g ^ (b : ℤ)) ^ Nat.gcdB a b = g := by
    rw [← zpow_mul, ← zpow_mul, ← zpow_add, ← Nat.gcd_eq_gcd_ab, h, Nat.cast_one, zpow_one]
  rw [← h1]
  exact H.mul_mem (H.zpow_mem (by rwa [zpow_natCast]) _) (H.zpow_mem (by rwa [zpow_natCast]) _)

section Connected

universe u₁ u₂ w

variable {C : Type u₁} [Category.{u₂} C] [GaloisCategory C] (F : C ⥤ FintypeCat.{w})
  [FiberFunctor F]

/-- **A connected object with a given fibre kernel.** For every object `E` of a Galois category
with fibre functor `F` there is a connected object `X` such that the automorphisms of `F` acting
trivially on `F.obj X` are those acting trivially on `F.obj E`. -/
theorem exists_isConnected_fiberKernel_eq (E : C) :
    ∃ X : C, IsConnected X ∧ fiberKernel F X = fiberKernel F E := by
  let t := MulAction.toPermHom (Aut F) (F.obj E)
  have hq := isOpen_fiberKernel F E
  rw [show fiberKernel F E = t.rangeRestrict.ker from (MonoidHom.ker_rangeRestrict t).symm] at hq
  obtain ⟨Z, z, hZ⟩ := exists_stabilizer_eq_comap F t.rangeRestrict hq ⊥
  have hZ' : MulAction.stabilizer (Aut F) z = fiberKernel F E := by
    rw [hZ]
    exact MonoidHom.ker_rangeRestrict t
  obtain ⟨Y, i, y, hy, hYc, hmono⟩ := fiber_in_connected_component F Z z
  have hinj : Function.Injective (F.map i) := injective_of_mono (FintypeCat.incl.map (F.map i))
  have hstab : ∀ σ : Aut F, σ • y = y ↔ σ ∈ fiberKernel F E := by
    intro σ
    rw [← hZ', MulAction.mem_stabilizer_iff, ← hy, mulAction_naturality]
    exact hinj.eq_iff.symm
  refine ⟨Y, hYc, le_antisymm ?_ ?_⟩
  · intro σ hσ
    exact (hstab σ).mp ((mem_fiberKernel_iff F).mp hσ y)
  · intro σ hσ
    rw [mem_fiberKernel_iff]
    intro y'
    have := FiberFunctor.isPretransitive_of_isConnected F Y
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (Aut F) y y'
    have hc : g⁻¹ * σ * g ∈ fiberKernel F E := by
      have := (fiberKernel_normal F E).conj_mem σ hσ g⁻¹
      rwa [inv_inv] at this
    rw [← mul_smul, show σ * g = g * (g⁻¹ * σ * g) by group, mul_smul, (hstab _).mpr hc]

omit [GaloisCategory C] [FiberFunctor F] in
/-- Isomorphic objects have the same fibre kernel, for every functor `F` to finite sets. -/
theorem fiberKernel_eq_of_iso {X Y : C} (i : X ≅ Y) : fiberKernel F X = fiberKernel F Y := by
  have key : ∀ {X Y : C} (i : X ≅ Y), fiberKernel F X ≤ fiberKernel F Y := by
    intro X Y i σ hσ
    rw [mem_fiberKernel_iff] at hσ ⊢
    intro y
    have hy : F.map i.hom (F.map i.inv y) = y := by
      rw [← FintypeCat.comp_apply, ← F.map_comp, i.inv_hom_id, F.map_id]
      rfl
    rw [← hy, mulAction_naturality, hσ]
  exact le_antisymm (key i) (key i.symm)

end Connected

section Transfer

universe u₁ u₂

variable {C : Type u₁} [Category.{u₂} C] [GaloisCategory C] (F F' : C ⥤ FintypeCat.{u₂})
  [FiberFunctor F] [FiberFunctor F']

/-- **Monodromy of `p`-power order at another fibre functor.** Let `F` and `F'` be fibre
functors of a Galois category, with values in the finite sets of the universe of its morphisms.
If every automorphism of `F` has a `p`-power power acting trivially on `F.obj X`, the same holds
for `F'`: the two fibre functors are isomorphic (weil-conjectures's
`nonempty_iso_of_fiberFunctor`). -/
theorem exists_pow_mem_fiberKernel_of_forall (X : C) (p : ℕ)
    (h : ∀ g : Aut F, ∃ m : ℕ, g ^ p ^ m ∈ fiberKernel F X) (g' : Aut F') :
    ∃ m : ℕ, g' ^ p ^ m ∈ fiberKernel F' X := by
  obtain ⟨θ⟩ := nonempty_iso_of_fiberFunctor F F'
  obtain ⟨m, hm⟩ := h ((Iso.conjAut θ).symm g')
  refine ⟨m, ?_⟩
  have h1 : g' ^ p ^ m = Iso.conjAut θ (((Iso.conjAut θ).symm g') ^ p ^ m) := by
    rw [map_pow, MulEquiv.apply_symm_apply]
  rw [h1, mem_fiberKernel_iff]
  intro s
  have h2 := (mem_fiberKernel_iff F).mp hm (θ.inv.app X s)
  rw [mulAction_def] at h2
  rw [mulAction_def, Iso.conjAut_hom]
  change θ.hom.app X ((((Iso.conjAut θ).symm g') ^ p ^ m).asIso.hom.app X (θ.inv.app X s)) = s
  rw [h2]
  exact ConcreteCategory.congr_hom (θ.inv_hom_id_app X) s

end Transfer

end Langlands.CategoryTheory.Galois

namespace AlgebraicGeometry.Scheme.FiniteEtale

section Pullback

variable {X Y : Scheme.{u}} (f : X ⟶ Y) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (y : Spec (.of Ω) ⟶ X)

/-- An automorphism of the fibre functor at `y` acts trivially on the fibre of the base change
`f^* P` exactly when its image under `pullbackPathHom f y` acts trivially on the fibre of `P` at
`y ≫ f`. -/
theorem mem_fiberKernel_pullback_iff (a : Aut (fiber y)) (P : Y.FiniteEtale) :
    a ∈ fiberKernel (fiber y) ((pullback f).obj P) ↔
      pullbackPathHom f y a ∈ fiberKernel (fiber (y ≫ f)) P := by
  rw [mem_fiberKernel_iff, mem_fiberKernel_iff]
  constructor
  · intro h z
    obtain ⟨w, rfl⟩ : ∃ w, (pullbackFiberIso f y).hom.app P w = z :=
      ⟨(pullbackFiberIso f y).inv.app P z,
        ConcreteCategory.congr_hom ((pullbackFiberIso f y).inv_hom_id_app P) z⟩
    rw [Langlands.Henniart.Laumon.pullbackPathHom_smul, h w]
  · intro h w
    apply Langlands.Henniart.Laumon.pullbackFiberIso_hom_app_injective f y P
    rw [← Langlands.Henniart.Laumon.pullbackPathHom_smul, h]

/-- **The fundamental group of a nonempty open of a regular scheme surjects.** For an open
immersion `j : U ⟶ Y` of connected schemes with `Y` regular and locally noetherian, and a
geometric point `b` of `U`, the homomorphism `π₁(U, b) → π₁(Y, b ≫ j)` is surjective
(weil-conjectures's `fundamentalGroupMap_surjective_of_isRegular`, for `pullbackPathHom`). -/
theorem pullbackPathHom_surjective_of_isOpenImmersion {U : Scheme.{u}} (j : U ⟶ Y)
    [IsOpenImmersion j] [ConnectedSpace U] [ConnectedSpace Y] [IsRegular Y]
    [IsLocallyNoetherian Y] (b : Spec (.of Ω) ⟶ U) :
    Function.Surjective (pullbackPathHom j b) := by
  intro σ
  have : Nonempty U := ⟨b (IsLocalRing.closedPoint Ω)⟩
  obtain ⟨GU, _, _⟩ := exists_isFundamentalGroup b
  obtain ⟨GC, _, _⟩ := exists_isFundamentalGroup (b ≫ j)
  obtain ⟨g', rfl⟩ := (PreGaloisCategory.toAut_bijective (fiber (b ≫ j)) GC).2 σ
  obtain ⟨g, rfl⟩ :=
    fundamentalGroupMap_surjective_of_isRegular j (pullbackFiberIso j b) GU GC g'
  refine ⟨PreGaloisCategory.toAut (fiber b) GU g, ?_⟩
  rw [pullbackPathHom_apply]
  ext P x
  obtain ⟨y, rfl⟩ : ∃ y, (pullbackFiberIso j b).hom.app P y = x :=
    ⟨(pullbackFiberIso j b).inv.app P x,
      ConcreteCategory.congr_hom ((pullbackFiberIso j b).inv_hom_id_app P) x⟩
  simp only [pullbackPathIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, ConcreteCategory.comp_apply]
  rw [Iso.hom_inv_id_app_apply, PreGaloisCategory.toAut_hom_app_apply]
  exact (fundamentalGroupMap_smul (pullbackFiberIso j b) GU GC g P y).symm

/-- A finite étale cover has `p`-group monodromy exactly when every automorphism of the fibre
functor has a `p`-power power acting trivially on its fibre. -/
theorem hasPGroupMonodromy_iff (p : ℕ) (E : X.FiniteEtale) :
    Langlands.Henniart.Laumon.HasPGroupMonodromy p y E ↔
      ∀ g : Aut (fiber y), ∃ m : ℕ, g ^ p ^ m ∈ fiberKernel (fiber y) E := by
  rw [Langlands.Henniart.Laumon.HasPGroupMonodromy,
    Langlands.Henniart.Laumon.isPGroup_range_toPermHom_iff]
  refine forall_congr' fun g => exists_congr fun m => ?_
  rw [mem_fiberKernel_iff]
  rfl

/-- `p`-group monodromy does not depend on the geometric point of a connected scheme. -/
theorem hasPGroupMonodromy_of_hasPGroupMonodromy [ConnectedSpace X] (p : ℕ) {Ω' : Type u}
    [Field Ω'] [IsSepClosed Ω'] (y' : Spec (.of Ω') ⟶ X) {E : X.FiniteEtale}
    (h : Langlands.Henniart.Laumon.HasPGroupMonodromy p y E) :
    Langlands.Henniart.Laumon.HasPGroupMonodromy p y' E := by
  rw [hasPGroupMonodromy_iff] at h ⊢
  exact exists_pow_mem_fiberKernel_of_forall (fiber y) (fiber y') E p h

/-- Powers of related automorphisms are related. -/
theorem ActRel.pow {Ω' : Type u} [Field Ω'] [IsSepClosed Ω'] {ψ : Ω →+* Ω'}
    {s : Spec (.of Ω) ⟶ Y} {s' : Spec (.of Ω') ⟶ Y} {b : Aut (fiber s)} {b' : Aut (fiber s')}
    (h : ActRel ψ b b') (m : ℕ) : ActRel ψ (b ^ m) (b' ^ m) := by
  induction m with
  | zero =>
    rw [pow_zero, pow_zero]
    exact ActRel.one
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul h

/-- **The automorphism of a fibre functor attached to an automorphism of the field.** A ring
automorphism `σ` of the separably closed field `Ω` with `Spec σ ≫ s = s` gives an automorphism
of the fibre functor at the geometric point `s : Spec Ω ⟶ Y`: weil-conjectures's
`fiberPrecompIso`, which acts on points by precomposition with `Spec σ`. -/
def fiberAutOfRingEquiv (s : Spec (.of Ω) ⟶ Y) (σ : Ω ≃+* Ω)
    (h : Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫ s = s) : Aut (fiber s) :=
  Aut.of (fiberPrecompIso s (specMapIso σ) h)

/-- The automorphism `fiberAutOfRingEquiv s σ h` sends a point `z` of a fibre at `s` to
`Spec σ ≫ z`. -/
theorem fiberAutOfRingEquiv_smul_left (s : Spec (.of Ω) ⟶ Y) (σ : Ω ≃+* Ω)
    (h : Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫ s = s) (P : Y.FiniteEtale)
    (z : (fiber s).obj P) :
    (fiberAutOfRingEquiv s σ h • z).left =
      Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫ z.left :=
  rfl

end Pullback

end AlgebraicGeometry.Scheme.FiniteEtale

namespace Langlands.Henniart.Laumon

open Scheme.FiniteEtale

/-- The coordinate exponent of the opposite end is the opposite exponent. -/
theorem FourierEnd.coordinateExponent_opposite (e : FourierEnd) :
    e.opposite.coordinateExponent = -e.coordinateExponent := by
  cases e <;> rfl

/-- The separable generic closure of the end field is separably closed. -/
local instance tameExtendIsSepClosed (k : Type u) [Field k] :
    IsSepClosed (endGenericClosure k) :=
  IsSepClosure.sep_closed (endField k)

section Monodromy

variable (k : Type u) [Field k]

/-- **Field automorphisms and the local monodromy.** Let `f : X ⟶ 𝔾_m` be a morphism, `y` a
geometric point of `X` with values in the separable generic closure `Ω` of the end field, `σ` a
ring automorphism of `Ω` and `α` an automorphism of the fibre functor at `y` acting on points by
precomposition with `Spec σ`. If `σ` is the underlying map of an element `τ` of the Galois group
of the end field, then the image of `α` in `π₁(𝔾_m, y ≫ f)` and the local monodromy of `τ` at
any end `e₀` are related along the inclusion `Ω → Ω̄`. -/
theorem actRel_pullbackPathHom_gmLocalMonodromy {X : Scheme.{u}} (f : X ⟶ gmOpen k)
    (e₀ : FourierEnd) (y : Spec (.of (endGenericClosure k)) ⟶ X)
    (σ : endGenericClosure k ≃+* endGenericClosure k) (τ : Gal(endGenericClosure k/endField k))
    (hτ : ∀ x, τ x = σ x) (α : Aut (fiber y))
    (hα : ∀ (P : X.FiniteEtale) (z : (fiber y).obj P),
      (α • z).left =
        Spec.map (CommRingCat.ofHom (σ : endGenericClosure k →+* endGenericClosure k)) ≫ z.left) :
    ActRel (endClosureInclusion k) (pullbackPathHom f y α) (gmLocalMonodromy k e₀ τ) := by
  intro P z z' hz
  have hw : ((pullbackFiberIso f y).inv.app P z).left ≫ pullback.fst P.obj.hom f = z.left := by
    rw [pullbackFiberIso_inv_app_left]
    exact pullback.lift_fst _ _ _
  have hc : endGaloisSpec k τ ≫ Spec.map (CommRingCat.ofHom (endClosureInclusion k)) =
      Spec.map (CommRingCat.ofHom (endClosureInclusion k)) ≫
        Spec.map (CommRingCat.ofHom (σ : endGenericClosure k →+* endGenericClosure k)) := by
    rw [endGaloisSpec, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← CommRingCat.ofHom_comp]
    congr 2
    ext x
    exact (fieldGaloisLift_algebraMap (endField k) (endGenericClosure k) τ x).trans
      (congrArg _ (hτ x))
  calc (gmLocalMonodromy k e₀ τ • z').left
      = endGaloisSpec k τ ≫ z'.left := gmLocalMonodromy_smul_left k e₀ τ P z'
    _ = endGaloisSpec k τ ≫ Spec.map (CommRingCat.ofHom (endClosureInclusion k)) ≫ z.left := by
        rw [hz]
    _ = (Spec.map (CommRingCat.ofHom (endClosureInclusion k)) ≫
          Spec.map (CommRingCat.ofHom (σ : endGenericClosure k →+* endGenericClosure k))) ≫
            z.left := by
        rw [← hc, Category.assoc]
    _ = Spec.map (CommRingCat.ofHom (endClosureInclusion k)) ≫
          (pullbackPathHom f y α • z).left := by
        refine (Category.assoc _ _ _).trans
          (congrArg (Spec.map (CommRingCat.ofHom (endClosureInclusion k)) ≫ ·) ?_)
        refine Eq.trans ?_ (pullbackPathHom_smul_left f y α P z).symm
        refine Eq.trans ?_ (congrArg (· ≫ pullback.fst P.obj.hom f)
          (hα ((Scheme.FiniteEtale.pullback f).obj P) ((pullbackFiberIso f y).inv.app P z)).symm)
        exact ((congrArg (Spec.map (CommRingCat.ofHom
          (σ : endGenericClosure k →+* endGenericClosure k)) ≫ ·) hw).symm).trans
            (Category.assoc _ _ _).symm

end Monodromy

section Level

variable (k : Type u) [Field k] {k' : Type u} [Field k'] [Algebra k k'] (n : ℕ) (e : FourierEnd)

/-- Let `c : k' → Ω` extend the constants and `ϖ` be an `n`-th root of the uniformizer `t` in
the separable generic closure `Ω`. The geometric point `Spec Ω̄ → Spec Ω → 𝔾_m,k'` attached to
`c` and `ϖ`, followed by the Kummer and constant-extension map of the end `e`, is the geometric
point of `𝔾_m,k` at the opposite end. -/
theorem gmEndPoint_opposite_eq (c : k' →+* endGenericClosure k)
    (hck : ∀ a : k, c (algebraMap k k' a) = algebraMap (endField k) (endGenericClosure k)
      ((endConstantHom k a : endRing k) : endField k))
    (ϖ : (endGenericClosure k)ˣ)
    (hϖ : (ϖ : endGenericClosure k) ^ n = algebraMap (endField k) (endGenericClosure k)
      ((endUniformizer k .zero : endRing k) : endField k)) :
    gmEndPoint k e.opposite = Spec.map (CommRingCat.ofHom (endClosureInclusion k)) ≫
      gmSpecHom c ϖ ≫ kummerConstantMap k k' n e := by
  rw [gmEndPoint_eq_gmSpecHom, gmSpecHom_comp_kummerConstantMap, specMap_comp_gmSpecHom]
  congr 1
  · ext a
    simp only [RingHom.comp_apply]
    rw [hck]
    rfl
  · apply Units.ext
    have hL : ((endPointUnit k e.opposite : (AlgebraicClosure (endGenericClosure k))ˣ) :
        AlgebraicClosure (endGenericClosure k)) =
        algebraMap (endField k) (AlgebraicClosure (endGenericClosure k))
          (((endUniformizer k .zero : endRing k) : endField k) ^ (-e.coordinateExponent)) := by
      rw [← FourierEnd.coordinateExponent_opposite]
      rfl
    have hR : ((Units.map (endClosureInclusion k : endGenericClosure k →* _)
        (ϖ ^ (-e.coordinateExponent * (n : ℤ))) : (AlgebraicClosure (endGenericClosure k))ˣ) :
          AlgebraicClosure (endGenericClosure k)) =
        (endClosureInclusion k (ϖ : endGenericClosure k) ^ n) ^ (-e.coordinateExponent) := by
      rw [Units.coe_map, Units.val_zpow_eq_zpow_val, mul_comm, zpow_mul, zpow_natCast,
        MonoidHom.coe_ofClass, map_zpow₀, map_pow]
    rw [hL]
    refine Eq.trans ?_ hR.symm
    rw [← map_pow, hϖ, map_zpow₀]
    rfl

end Level

section Valuation

open scoped NNReal

/-- **Extension over the origin from a valuation.** Let `k'` be a perfect field, `Ω` a separably
closed field with a valuation `v` with values in `ℝ≥0`, `c : k' → Ω` a homomorphism mapping
nonzero elements to elements of valuation `1` and `ϖ` a unit of `Ω` of valuation less than `1`,
such that every element of `Ω` is a root of a polynomial over `k'[X]` whose image over `Ω` under
the evaluation at `ϖ` is separable. Let `Z` be a connected finite étale cover of `𝔾_m` over
`k'`. Suppose that every ring automorphism `σ` of `Ω` that fixes the image of `k'[X]` and moves
every element integral over that image by an element of valuation less than `1` fixes the points
of the fibre of `Z` at the geometric point attached to `c` and `ϖ`. Then `Z` is the restriction
of a finite étale cover of `Spec k'[X]`. -/
theorem exists_pullback_gmToSpecPolynomial_iso_of_valuation {k' : Type u} [Field k']
    [PerfectField k'] {Ω : Type u} [Field Ω] [IsSepClosed Ω] (v : Valuation Ω ℝ≥0)
    (c : k' →+* Ω) (ϖ : Ωˣ) (hc : ∀ a, a ≠ 0 → v (c a) = 1) (hϖ : v (ϖ : Ω) < 1)
    (hsep : ∀ x : Ω, ∃ f : k'[X][X], (f.map (eval₂RingHom c (ϖ : Ω))).Separable ∧
      eval₂ (eval₂RingHom c (ϖ : Ω)) x f = 0)
    (Z : (gmOpen k' : Scheme.{u}).FiniteEtale) [PreGaloisCategory.IsConnected Z]
    (hZ : ∀ σ : Ω ≃+* Ω, (∀ h, σ (eval₂RingHom c (ϖ : Ω) h) = eval₂RingHom c (ϖ : Ω) h) →
      (∀ b : Ω, (eval₂RingHom c (ϖ : Ω)).IsIntegralElem b → v (σ b - b) < 1) →
      ∀ t : (fiber (gmSpecHom c ϖ)).obj Z,
        Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫ t.left = t.left) :
    ∃ Z' : (Spec (.of k'[X])).FiniteEtale,
      Nonempty ((Scheme.FiniteEtale.pullback (gmToSpecPolynomial k')).obj Z' ≅ Z) := by
  have hinj := eval₂RingHom_injective_of_valuation v c (ϖ : Ω) hc hϖ ϖ.ne_zero
  have := valuationIdeal_isMaximal v c (ϖ : Ω) hc hϖ
  refine exists_pullback_gmToSpecPolynomial_iso k' c ϖ hinj hsep
    (valuationIdeal v c (ϖ : Ω) hc hϖ.le) (exists_mem_valuationIdeal_eq v c (ϖ : Ω) hc hϖ) Z
    fun σ hσφ hσP t => hZ σ hσφ (fun b hb => ?_) t
  obtain ⟨d, hd, hdb⟩ := hσP ⟨b, (isIntegralElem_iff_isIntegral_range _ b).mp hb⟩
  rw [← hdb]
  exact hd

end Valuation

section Inertia

variable (k : Type u) [Field k] [Finite k] {k' : Type u} [Field k'] [Algebra k k'] (n : ℕ)
  (e : FourierEnd) [Module.Finite k k']

/-- **Inertia at the origin acts trivially above a tame cover with `p`-group monodromy.** Let
`k` be a finite field of characteristic `p`, `k'` a finite extension, `c : k' → Ω` a
homomorphism extending the constants and `ϖ` an `n`-th root of the uniformizer `t` in the
separable generic closure `Ω`, with `n ≥ 1`; let `y` be the geometric point of `𝔾_m,k'` attached
to `c` and `ϖ` and `q = kummerConstantMap k k' n e`. Let `E` be a cover of `𝔾_m,k` tame at
`e.opposite` such that every automorphism of the fibre functor at `y` has a `p`-power power
acting trivially on the fibre of `q^* E`. Then every ring automorphism `σ` of `Ω` that fixes the
image of `k'[X]` under the evaluation at `ϖ` and moves every element integral over that image by
an element of valuation less than `1` for `endClosureValuation k` acts by precomposition on the
fibres at `y` as an automorphism of the fibre functor that acts trivially on the fibre of
`q^* E`. -/
theorem exists_aut_mem_fiberKernel_of_inertia (hn0 : n ≠ 0)
    (c : k' →+* endGenericClosure k)
    (hck : ∀ a : k, c (algebraMap k k' a) = algebraMap (endField k) (endGenericClosure k)
      ((endConstantHom k a : endRing k) : endField k))
    (ϖ : (endGenericClosure k)ˣ)
    (hϖ : (ϖ : endGenericClosure k) ^ n = algebraMap (endField k) (endGenericClosure k)
      ((endUniformizer k .zero : endRing k) : endField k))
    (E : (gmOpen k : Scheme.{u}).FiniteEtale) (hE : IsTameCoverAt k e.opposite E)
    (hp : ∀ g : Aut (fiber (gmSpecHom c ϖ)), ∃ m : ℕ, g ^ ringChar k ^ m ∈
      fiberKernel (fiber (gmSpecHom c ϖ))
        ((Scheme.FiniteEtale.pullback (kummerConstantMap k k' n e)).obj E))
    (σ : endGenericClosure k ≃+* endGenericClosure k)
    (hσφ : ∀ h, σ (eval₂RingHom c (ϖ : endGenericClosure k) h) =
      eval₂RingHom c (ϖ : endGenericClosure k) h)
    (hσ : ∀ b : endGenericClosure k,
      (eval₂RingHom c (ϖ : endGenericClosure k)).IsIntegralElem b →
        endClosureValuation k (σ b - b) < 1) :
    ∃ α : Aut (fiber (gmSpecHom c ϖ)),
      α ∈ fiberKernel (fiber (gmSpecHom c ϖ))
        ((Scheme.FiniteEtale.pullback (kummerConstantMap k k' n e)).obj E) ∧
      ∀ (P : (gmOpen k' : Scheme.{u}).FiniteEtale) (z : (fiber (gmSpecHom c ϖ)).obj P),
        (α • z).left = Spec.map (CommRingCat.ofHom
          (σ : endGenericClosure k →+* endGenericClosure k)) ≫ z.left := by
  have hpprime : (ringChar k).Prime := CharP.char_is_prime k (ringChar k)
  obtain ⟨τ, hτI, hτ⟩ := exists_mem_fixingSubgroup_endUnramifiedField_of_inertia k c hck
    (ϖ : endGenericClosure k) hn0 hϖ σ hσφ hσ
  have hfix : Spec.map (CommRingCat.ofHom
      (σ : endGenericClosure k →+* endGenericClosure k)) ≫ gmSpecHom c ϖ = gmSpecHom c ϖ := by
    rw [specMap_comp_gmSpecHom]
    congr 1
    · refine RingHom.ext fun a => ?_
      have := hσφ (Polynomial.C a)
      rwa [coe_eval₂RingHom, eval₂_C] at this
    · apply Units.ext
      have := hσφ Polynomial.X
      rwa [coe_eval₂RingHom, eval₂_X] at this
  obtain ⟨α, hα⟩ : ∃ α : Aut (fiber (gmSpecHom c ϖ)),
      ∀ (P : (gmOpen k' : Scheme.{u}).FiniteEtale) (z : (fiber (gmSpecHom c ϖ)).obj P),
        (α • z).left = Spec.map (CommRingCat.ofHom
          (σ : endGenericClosure k →+* endGenericClosure k)) ≫ z.left :=
    ⟨fiberAutOfRingEquiv (gmSpecHom c ϖ) σ hfix,
      fiberAutOfRingEquiv_smul_left (gmSpecHom c ϖ) σ hfix⟩
  refine ⟨α, ?_, hα⟩
  have hrel := actRel_pullbackPathHom_gmLocalMonodromy k (kummerConstantMap k k' n e) e.opposite
    (gmSpecHom c ϖ) σ τ hτ α hα
  -- the tame exponent of the cover at the opposite end
  have hS : IsOpen (((fiberKernel (fiber (gmEndPoint k e.opposite)) E).comap
      (gmLocalMonodromy k e.opposite) : Subgroup Gal(endGenericClosure k/endField k)) :
        Set Gal(endGenericClosure k/endField k)) :=
    (isOpen_fiberKernel (fiber (gmEndPoint k e.opposite)) E).preimage
      (gmLocalMonodromy_continuous k e.opposite)
  obtain ⟨M, -, hMp, hTI, -⟩ := exists_tame_exponent_of_endWildInertia_le k _ hS
    (fun σ hσ => (mem_fiberKernel_iff _).mpr fun x => hE σ hσ x)
  have h1 : α ^ M ∈ fiberKernel (fiber (gmSpecHom c ϖ))
      ((Scheme.FiniteEtale.pullback (kummerConstantMap k k' n e)).obj E) := by
    rw [mem_fiberKernel_pullback_iff, map_pow]
    refine ((hrel.pow M).mem_fiberKernel_iff (gmEndPoint_opposite_eq k n e c hck ϖ hϖ) E).mpr ?_
    rw [← map_pow]
    exact hTI τ hτI
  obtain ⟨m, h2⟩ := hp α
  exact mem_of_pow_mem_of_coprime _
    (Nat.Coprime.pow_left m ((Nat.Prime.coprime_iff_not_dvd hpprime).mpr hMp)) h2 h1

end Inertia

section Main

variable (k : Type u) [Field k] [Finite k] (k' : Type u) [Field k'] [Algebra k k'] (n : ℕ)
  (e : FourierEnd) [NeZero (n : k')] [Module.Finite k k'] [Algebra.IsSeparable k k']

local notation "𝕊" => Spec (CommRingCat.of k'[X])

/-- The spectrum of a polynomial ring over a field is regular. -/
theorem isRegular_spec_polynomial : IsRegular 𝕊 := by
  have hsm : Smooth (Spec.map (CommRingCat.ofHom (C : k' →+* k'[X]))) := by
    rw [← affineLine.isoSpecPolynomial_inv_over]
    infer_instance
  exact IsRegular.of_smooth (Spec.map (CommRingCat.ofHom (C : k' →+* k'[X])))

/-- **Extension over the origin above a Kummer and constant-extension level.** Let `k` be a
finite field of characteristic `p`, `k'` a finite separable extension of `k`, `n` an integer not
zero in `k'`, `e` an end and `q = kummerConstantMap k k' n e : 𝔾_m,k' → 𝔾_m,k`. Let `E` be a
finite étale cover of `𝔾_m,k` tame at the opposite end `e.opposite` whose inverse image `q^* E`
has `p`-group monodromy at a geometric point `y₀` of `𝔾_m,k'`. Then there is a finite étale
cover `Z` of `Spec k'[X]` with `p`-group monodromy at the image of `y₀` whose restriction to
`𝔾_m,k'` has the same fibre kernel at `y₀` as `q^* E`. -/
theorem exists_hasPGroupMonodromy_fiberKernel_pullback_eq
    (E : (gmOpen k : Scheme.{u}).FiniteEtale) (hE : IsTameCoverAt k e.opposite E)
    {Ω₀ : Type u} [Field Ω₀] [IsSepClosed Ω₀] (y₀ : Spec (.of Ω₀) ⟶ (gmOpen k' : Scheme.{u}))
    (hp : HasPGroupMonodromy (ringChar k) y₀
      ((Scheme.FiniteEtale.pullback (kummerConstantMap k k' n e)).obj E)) :
    ∃ Z : (𝕊).FiniteEtale,
      HasPGroupMonodromy (ringChar k) (y₀ ≫ gmToSpecPolynomial k') Z ∧
        fiberKernel (fiber y₀) ((Scheme.FiniteEtale.pullback (gmToSpecPolynomial k')).obj Z) =
          fiberKernel (fiber y₀)
            ((Scheme.FiniteEtale.pullback (kummerConstantMap k k' n e)).obj E) := by
  classical
  have hfin : Finite k' := Module.finite_of_finite k
  have : PerfectField k' := inferInstance
  have hn0 : n ≠ 0 := fun h => NeZero.ne (n : k') (by rw [h, Nat.cast_zero])
  have := isRegular_spec_polynomial k'
  have : IsLocallyNoetherian 𝕊 := inferInstance
  have : ConnectedSpace 𝕊 := inferInstance
  -- the constants and a root of the uniformizer
  obtain ⟨c, hck⟩ : ∃ c : k' →+* endGenericClosure k, ∀ a : k, c (algebraMap k k' a) =
      algebraMap (endField k) (endGenericClosure k)
        ((endConstantHom k a : endRing k) : endField k) := by
    let _ : Algebra k (endGenericClosure k) :=
      ((algebraMap (endField k) (endGenericClosure k)).comp
        ((endRing k).subtype.comp (endConstantHom k))).toAlgebra
    exact ⟨(IsSepClosed.lift : k' →ₐ[k] endGenericClosure k).toRingHom,
      fun a => (IsSepClosed.lift : k' →ₐ[k] endGenericClosure k).commutes a⟩
  have : NeZero (n : endGenericClosure k) :=
    ⟨by rw [← map_natCast c]; exact (map_ne_zero c).mpr (NeZero.ne _)⟩
  obtain ⟨ϖ₀, hϖ₀⟩ := IsSepClosed.exists_pow_nat_eq
    (algebraMap (endField k) (endGenericClosure k)
      ((endUniformizer k .zero : endRing k) : endField k)) n
  have hϖ0 : ϖ₀ ≠ 0 := by
    rintro rfl
    rw [zero_pow hn0] at hϖ₀
    exact endUniformizer_coe_ne_zero k .zero
      ((map_eq_zero (algebraMap (endField k) (endGenericClosure k))).mp hϖ₀.symm)
  obtain ⟨ϖ, rfl⟩ : ∃ ϖ : (endGenericClosure k)ˣ, (ϖ : endGenericClosure k) = ϖ₀ :=
    ⟨Units.mk0 ϖ₀ hϖ0, rfl⟩
  have hc : ∀ a : k', a ≠ 0 → endClosureValuation k (c a) = 1 :=
    valuation_eq_one_of_isAlgebraic (endClosureValuation k)
      (algebraMap (endField k) (endGenericClosure k)) c hck
      (fun a ha ha0 => endClosureValuation_eq_one_of_mem_endConstants k ha ha0)
  have hϖlt : endClosureValuation k (ϖ : endGenericClosure k) < 1 :=
    valuation_lt_one_of_pow_eq (endClosureValuation k) hϖ₀
      (endClosureValuation_endUniformizer_lt_one k)
  have hsep : ∀ x : endGenericClosure k, ∃ f : k'[X][X],
      (f.map (eval₂RingHom c (ϖ : endGenericClosure k))).Separable ∧
        eval₂ (eval₂RingHom c (ϖ : endGenericClosure k)) x f = 0 := fun x =>
    exists_separable_map_eval₂RingHom (algebraMap (endField k) (endGenericClosure k)) c
      (ϖ : endGenericClosure k) n hck hϖ₀ (exists_separable_eval₂_ratFunc k x)
  have hp₁ := (hasPGroupMonodromy_iff (gmSpecHom c ϖ) (ringChar k) _).mp
    (hasPGroupMonodromy_of_hasPGroupMonodromy y₀ (ringChar k) (gmSpecHom c ϖ) hp)
  -- a connected cover with the same kernel extends over the origin
  obtain ⟨C₀, hC₀conn, hC₀⟩ := exists_isConnected_fiberKernel_eq (fiber (gmSpecHom c ϖ))
    ((Scheme.FiniteEtale.pullback (kummerConstantMap k k' n e)).obj E)
  obtain ⟨Z, ⟨i⟩⟩ := exists_pullback_gmToSpecPolynomial_iso_of_valuation (endClosureValuation k)
    c ϖ hc hϖlt hsep C₀ (fun σ hσφ hσ t => by
      obtain ⟨α, hαker, hα⟩ := exists_aut_mem_fiberKernel_of_inertia k n e hn0 c hck ϖ hϖ₀ E hE
        hp₁ σ hσφ hσ
      rw [← hα]
      exact congrArg (fun w => w.left) ((mem_fiberKernel_iff _).mp (hC₀.ge hαker) t))
  have hker₁ := (fiberKernel_eq_of_iso (fiber (gmSpecHom c ϖ)) i).trans hC₀
  have hker₀ : fiberKernel (fiber y₀)
      ((Scheme.FiniteEtale.pullback (gmToSpecPolynomial k')).obj Z) =
      fiberKernel (fiber y₀)
        ((Scheme.FiniteEtale.pullback (kummerConstantMap k k' n e)).obj E) :=
    le_antisymm
      (fiberKernel_le_of_fiberKernel_le (fiber (gmSpecHom c ϖ)) (fiber y₀) hker₁.le)
      (fiberKernel_le_of_fiberKernel_le (fiber (gmSpecHom c ϖ)) (fiber y₀) hker₁.ge)
  refine ⟨Z, ?_, hker₀⟩
  rw [hasPGroupMonodromy_iff]
  intro g
  obtain ⟨h, rfl⟩ := pullbackPathHom_surjective_of_isOpenImmersion (gmToSpecPolynomial k') y₀ g
  obtain ⟨m, hm⟩ := (hasPGroupMonodromy_iff y₀ (ringChar k) _).mp hp h
  refine ⟨m, ?_⟩
  rw [← map_pow, ← mem_fiberKernel_pullback_iff, hker₀]
  exact hm

end Main

end Langlands.Henniart.Laumon
