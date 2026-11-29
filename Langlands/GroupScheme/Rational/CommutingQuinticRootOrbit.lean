import Langlands.GroupScheme.Lie.TangentGaloisTransport
import Langlands.GroupScheme.Lie.SplitRootExtremal
import Langlands.GroupScheme.Lie.WeightLineGaloisCoordinates
import Langlands.GroupScheme.Rational.GaloisUnipotentOrbitSemisimpleSubgroup
import Langlands.GroupScheme.Lie.GeneratedSubgroupLieSimple
import Langlands.GroupScheme.Rational.NormalizedRootExistenceProof
import Langlands.GroupScheme.Rational.VectorGroupUnipotent
import Langlands.GroupScheme.Reductive.LinkedRootParametrization
import Langlands.LinearAlgebra.LieExtremalCommutingConjugate
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-! # A commuting quintic orbit of root vectors yields a proper isotropic subgroup -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.GroupScheme

set_option maxHeartbeats 650000
set_option maxRecDepth 4096

set_option backward.isDefEq.respectTransparency false in
private local instance affineBaseChange {S T : Scheme.{u}} (b : T ⟶ S) (G : GroupScheme S)
    [IsAffineHom G.X.hom] : IsAffineHom ((GroupScheme.baseChange b).obj G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom b)
  exact MorphismProperty.pullback_snd _ _ ‹IsAffineHom G.X.hom›

private local instance vectorGroupAffine (K : Type u) [Field K] :
    IsAffineHom (VectorGroup.groupScheme (CommRingCat.of K) 1).X.hom :=
  VectorGroup.isAffineHom_groupScheme _ _


private theorem isExtremal_map_semilinear {K : Type u} [Field K]
    {V : Type u} [LieRing V] [LieAlgebra K V] (τ : K ≃+* K)
    (e : letI := RingHomInvPair.of_ringEquiv τ
      letI := RingHomInvPair.symm (τ : K →+* K) (τ.symm : K →+* K)
      V ≃ₛₗ[(τ : K →+* K)] V)
    (he : ∀ x y, e ⁅x, y⁆ = ⁅e x, e y⁆) {x : V} (hx : Langlands.Lie.IsExtremal K x) :
    Langlands.Lie.IsExtremal K (e x) := by
  let := RingHomInvPair.of_ringEquiv τ
  let := RingHomInvPair.symm (τ : K →+* K) (τ.symm : K →+* K)
  obtain ⟨c, hc⟩ := hx
  let d : V →ₗ[K] K := {
    toFun z := τ (c (e.symm z))
    map_add' a b := by simp only [map_add]
    map_smul' t z := by
      rw [e.symm.map_smulₛₗ, map_smul, smul_eq_mul]
      change τ (τ.symm t * c (e.symm z)) = t * τ (c (e.symm z))
      rw [map_mul, RingEquiv.apply_symm_apply] }
  refine ⟨d, fun z => ?_⟩
  obtain ⟨z, rfl⟩ := e.surjective z
  have h := congrArg e (hc z)
  rw [he, he, e.map_smulₛₗ] at h
  change ⁅e x, ⁅e x, e z⁆⁆ = τ (c (e.symm (e z))) • e x
  rwa [LinearEquiv.symm_apply_apply]

private theorem vectorLie_span_standardEpsilon (K : Type u) [Field K] :
    Submodule.span K {VectorGroup.standardEpsilon K} =
      (⊤ : Submodule K (Additive (lieKernel (VectorGroup.groupScheme (CommRingCat.of K) 1) K))) := by
  let e := RelativeRoot.vectorLieCoordinates (VectorGroup.coordinates (CommRingCat.of K) 1)
    VectorGroup.isNaturalVectorCoordinates (CommAlgCat.of K K)
  have h : Module.finrank K (⊤ : Submodule K (Additive (lieKernel (VectorGroup.groupScheme (CommRingCat.of K) 1) K))) = 1 := by
    rw [finrank_top, e.finrank_eq]
    simp
  exact (eq_span_singleton_of_mem_of_finrank_eq_one h Submodule.mem_top
    (VectorGroup.standardEpsilon_ne_zero K)).symm

private theorem tangentSubmodule_additiveHom {K : Type u} [Field K]
    {H : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom H.X.hom]
    (f : VectorGroup.groupScheme (CommRingCat.of K) 1 ⟶ H) (hf : IsClosedSubgroup f) :
    RelativeRoot.tangentSubmodule (SubgroupFunctor.range f) =
      Submodule.span K (Set.singleton (Lie.targetMapLinear f K (VectorGroup.standardEpsilon K))) := by
  let : Mono f.hom.hom := hf.mono_overHom
  rw [RelativeRoot.tangentSubmodule_range f, ← Submodule.map_top, ← vectorLie_span_standardEpsilon K,
    Submodule.map_span, Set.image_singleton]
  rfl

section GaloisAction

variable (k K : Type u) [Field k] [Field K] [Algebra k K]
    (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom]

local notation "b" => algebraBaseMap k K
local notation "GK" => CategoryTheory.Functor.obj (GroupScheme.baseChange b) G
local notation "V" => Additive (lieKernel GK K)
local notation "Ga" => VectorGroup.groupScheme (CommRingCat.of K) 1

private def galoisPerm : (K ≃ₐ[k] K) →* Equiv.Perm V where
  toFun σ := (Lie.baseChangeGaloisEquiv k K G σ).toEquiv
  map_one' := Equiv.ext (Lie.baseChangeGaloisEquiv_one k K G)
  map_mul' σ τ := Equiv.ext (Lie.baseChangeGaloisEquiv_mul k K G σ τ)


end GaloisAction

section RootOrbit

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [CharZero k] [CharZero K]
    [FiniteDimensional k K] [IsGalois k K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom]

local notation "B" => GroupScheme.baseChange (algebraBaseMap k K)
local notation "GK" => CategoryTheory.Functor.obj B G
local notation "V" => Additive (lieKernel GK K)
local notation "Ga" => VectorGroup.groupScheme (CommRingCat.of K) 1

omit [CharZero k] [CharZero K] in
private theorem exists_quintic_power (hK : Module.finrank k K = 5)
    {σ : K ≃ₐ[k] K} (hσ : σ ≠ 1) (τ : K ≃ₐ[k] K) :
    ∃ i : Fin 5, σ ^ i.val = τ := by
  have hcard := (IsGalois.card_aut_eq_finrank k K).trans hK
  have hdvd := orderOf_dvd_natCard σ
  rw [hcard] at hdvd
  have ho := ((Nat.dvd_prime Nat.prime_five).mp hdvd).resolve_left
    (fun h => hσ (orderOf_eq_one_iff.mp h))
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (mem_zpowers_of_prime_card hcard hσ : τ ∈ _)
  let m : ℤ := n % 5
  have hm : 0 ≤ m := Int.emod_nonneg _ (by decide)
  have hm5 : m < 5 := Int.emod_lt_of_pos _ (by decide)
  refine ⟨⟨m.toNat, by omega⟩, ?_⟩
  have h := zpow_mod_orderOf σ n
  rw [ho] at h
  change σ ^ m = σ ^ n at h
  rw [← Int.toNat_of_nonneg hm, zpow_natCast] at h
  exact h.trans hn

omit [CharZero k] in
/-- The semisimple group whose scalar extension is generated by the Galois conjugates of a
one-parameter subgroup with extremal tangent vector, over a quintic Galois extension, is
absolutely almost simple. -/
private theorem isAbsolutelyAlmostSimple_of_rootOrbit_generated
    (hK : Module.finrank k K = 5)
    {D : GroupScheme (Spec (CommRingCat.of k))} (j : D ⟶ G) (hj : IsClosedSubgroup j)
    (hD : IsSemisimple D) (f : Ga ⟶ GK) (hf : IsClosedSubgroup f)
    (hgen : IsGeneratedByFamily (fun σ : K ≃ₐ[k] K =>
      (GroupScheme.baseChange (galoisBaseMap k K σ)).obj Ga) (radicalGaloisHom f)
      (CategoryTheory.Functor.map B j))
    (hext : Langlands.Lie.IsExtremal K
      (Lie.targetMapLinear f K (VectorGroup.standardEpsilon K))) :
    IsAbsolutelyAlmostSimple D := by
  let : LocallyOfFiniteType (GK).X.hom := inferInstanceAs
    (LocallyOfFiniteType (Limits.pullback.snd G.X.hom (algebraBaseMap k K)))
  let : Mono f.hom.hom := hf.mono_overHom
  let g (τ : K ≃ₐ[k] K) := Lie.baseChangeGaloisEquiv k K G τ
  let y := Lie.targetMapLinear f K (VectorGroup.standardEpsilon K)
  have hy : y ≠ 0 := fun h => VectorGroup.standardEpsilon_ne_zero K
    ((Lie.targetMapLinear_injective f K) (h.trans (map_zero _).symm))
  have hglie (τ : K ≃ₐ[k] K) (x z : V) : g τ ⁅x, z⁆ = ⁅g τ x, g τ z⁆ :=
    Lie.baseChangeGaloisEquiv_lie k K τ G x z
  have hginj (τ : K ≃ₐ[k] K) : Function.Injective (g τ) := (g τ).injective
  have hGa : RelativeRoot.IsVectorGroupOfDimension Ga 1 :=
    ⟨VectorGroup.coordinates _ _, VectorGroup.isNaturalVectorCoordinates⟩
  let : ConnectedSpace (Ga).X.left := hGa.connectedSpace
  let : IsAffineHom (Ga).X.hom := hf.isAffineHom
  let : LocallyOfFiniteType (Ga).X.hom := hf.locallyOfFiniteType
  let : Smooth (Ga).X.hom := affineCartierSmooth K Ga inferInstance inferInstance
  have hF (τ : K ≃ₐ[k] K) : IsClosedSubgroup (radicalGaloisHom f τ) ∧
      Smooth ((GroupScheme.baseChange (galoisBaseMap k K τ)).obj Ga).X.hom ∧
      ConnectedSpace ((GroupScheme.baseChange (galoisBaseMap k K τ)).obj Ga).X.left := by
    have h := smooth_affine_connected_galoisTranslate (k := k) Ga τ
    exact ⟨(hf.baseChange (galoisBaseMap k K τ)).comp_iso
      (descentBaseChangeIso (algebraBaseMap k K) (galoisBaseMap k K τ)
        (galoisBaseMap_over k K τ) G), h.1, h.2.2⟩
  have htan (τ : K ≃ₐ[k] K) : RelativeRoot.tangentSubmodule
      (SubgroupFunctor.range (radicalGaloisHom f τ)) = Submodule.span K {g τ y} := by
    have htransport : SubgroupFunctor.range (radicalGaloisHom f τ) =
        SubgroupFunctor.galoisTransport k K G τ (SubgroupFunctor.range f) := by
      change _ = SubgroupFunctor.descentTransport _ _ _ _ _
      rw [SubgroupFunctor.descentTransport_range]
      rfl
    rw [htransport]
    apply le_antisymm
    · intro z hz
      obtain ⟨z₀, rfl⟩ := (g τ).surjective z
      have hz₀ := (Lie.mem_tangentSubmodule_galoisTransport k K τ G
        (SubgroupFunctor.range f) z₀).mp hz
      rw [tangentSubmodule_additiveHom f hf] at hz₀
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hz₀
      change c • y = z₀ at hc
      rw [← hc, LinearEquiv.map_smulₛₗ]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      apply (Lie.mem_tangentSubmodule_galoisTransport k K τ G (SubgroupFunctor.range f) y).mpr
      exact ⟨(VectorGroup.standardEpsilon K).toMul.val, rfl⟩
  have hDK : IsSemisimple (CategoryTheory.Functor.obj B D) := isSemisimpleFieldExtension k K D hD
  let : IsAffineHom D.X.hom := hj.isAffineHom
  let : LocallyOfFiniteType D.X.hom := hj.locallyOfFiniteType
  let : IsAffineHom (CategoryTheory.Functor.obj B D).X.hom := inferInstanceAs
    (IsAffineHom (Limits.pullback.snd D.X.hom (algebraBaseMap k K)))
  let : LocallyOfFiniteType (CategoryTheory.Functor.obj B D).X.hom := inferInstanceAs
    (LocallyOfFiniteType (Limits.pullback.snd D.X.hom (algebraBaseMap k K)))
  have hy1 : ∃ τ : K ≃ₐ[k] K, g τ y ≠ 0 :=
    ⟨1, fun h => hy (hginj 1 (h.trans (map_zero _).symm))⟩
  have hextτ (τ : K ≃ₐ[k] K) (t : V) : ∃ c : K, ⁅g τ y, ⁅g τ y, t⁆⁆ = c • g τ y := by
    obtain ⟨c, hc⟩ := isExtremal_map_semilinear τ.toRingEquiv (g τ) (hglie τ) hext
    exact ⟨c t, hc t⟩
  have htrans (α β : K ≃ₐ[k] K) : ⁅g α y, g (α * β) y⁆ = g α ⁅y, g β y⁆ := by
    rw [hglie]
    exact congrArg (fun z => ⁅g α y, z⁆) (Lie.baseChangeGaloisEquiv_mul k K G α β y)
  obtain ⟨τ, ρ, hτρ⟩ := exists_lie_ne_zero_of_generated (CategoryTheory.Functor.map B j) hDK
    (radicalGaloisHom f) hF hgen (fun τ => g τ y) htan hy1
  have hρ₀ : ⁅y, g (τ⁻¹ * ρ) y⁆ ≠ 0 := by
    intro h
    apply hτρ
    have ht := htrans τ (τ⁻¹ * ρ)
    rw [mul_inv_cancel_left, h, map_zero] at ht
    exact ht
  have hne1 : τ⁻¹ * ρ ≠ 1 := by
    intro h
    apply hρ₀
    rw [h]
    change ⁅y, Lie.baseChangeGaloisEquiv k K G 1 y⁆ = 0
    rw [Lie.baseChangeGaloisEquiv_one, lie_self]
  apply IsAbsolutelyAlmostSimple.of_fieldExtension (K := K)
  apply generatedSubgroupLieSimple K GK (CategoryTheory.Functor.obj B D)
    (CategoryTheory.Functor.map B j) hDK (K ≃ₐ[k] K) _ (radicalGaloisHom f) hF hgen
    (fun τ => g τ y) htan hy1 hextτ
  intro P hP
  have hstep (α : K ≃ₐ[k] K) : P α ↔ P (α * (τ⁻¹ * ρ)) := by
    apply hP α
    change ⁅g α y, g (α * (τ⁻¹ * ρ)) y⁆ ≠ 0
    rw [htrans]
    exact fun h => hρ₀ (hginj α (h.trans (map_zero _).symm))
  have hpow (n : ℕ) : P 1 ↔ P ((τ⁻¹ * ρ) ^ n) := by
    induction n with
    | zero => rw [pow_zero]
    | succ n ih =>
      rw [pow_succ]
      exact ih.trans (hstep _)
  have hall (α : K ≃ₐ[k] K) : P 1 ↔ P α := by
    obtain ⟨i, hi⟩ := exists_quintic_power hK hne1 α
    rw [← hi]
    exact hpow i.val
  by_cases h1 : P 1
  · exact Or.inl fun α => (hall α).mp h1
  · exact Or.inr fun α hα => h1 ((hall α).mpr hα)

/-- A commuting root vector has a proper semisimple subgroup of Lie dimension at most 25
that is absolutely almost simple and becomes isotropic over the quintic extension. -/
theorem proper_absolutelyAlmostSimple_of_commuting_rootVector
    (hG : IsSemisimple G) (hGani : IsAnisotropic G) (hK : Module.finrank k K = 5)
    (hdim : 25 < Lie.dimension GK) (p : SplitPinning GK)
    (hsym : ∀ a b : p.base.support, p.rootDatum.pairing a.val b.val =
      p.rootDatum.pairing b.val a.val)
    (r : p.rootIndex) {x : V} (hx : x ≠ 0) (hr : x ∈ weightSpace p.inclusion (p.rootDatum.root r))
    (σ : K ≃ₐ[k] K) (hσ : σ ≠ 1) (hcomm : ⁅x, Lie.baseChangeGaloisEquiv k K G σ x⁆ = 0) :
    ∃ (D : GroupScheme (Spec (CommRingCat.of k))) (j : D ⟶ G) (hDa : IsAffineHom D.X.hom),
      IsClosedSubgroup j ∧ IsSemisimple D ∧ SubgroupFunctor.range j ≠ ⊤ ∧
        ¬ IsAnisotropic (CategoryTheory.Functor.obj B D) ∧ @Lie.dimension k _ D hDa ≤ 25 ∧
          IsAbsolutelyAlmostSimple D := by
  let : LocallyOfFiniteType (GK).X.hom := inferInstanceAs
    (LocallyOfFiniteType (Limits.pullback.snd G.X.hom (algebraBaseMap k K)))
  let : Smooth (GK).X.hom := p.isConnectedReductive.smooth
  let ex := galoisPerm k K G σ
  have hpow : ex ^ 5 = 1 := by
    change galoisPerm k K G σ ^ 5 = 1
    rw [← map_pow, show σ ^ 5 = 1 from
      (show Nat.card (K ≃ₐ[k] K) = 5 from (IsGalois.card_aut_eq_finrank k K).trans hK) ▸
        pow_card_eq_one' (x := σ), map_one]
  let W := LieSubalgebra.lieSpan K V (Set.range fun i : Fin 5 => (ex ^ i.val) x)
  have hext : Langlands.Lie.IsExtremal K x := Lie.isExtremal_of_rootVector p hsym r hx hr
  have hiter (i : Fin 5) : Langlands.Lie.IsExtremal K ((ex ^ i.val) x) := by
    change Langlands.Lie.IsExtremal K ((galoisPerm k K G σ ^ i.val) x)
    rw [← map_pow]
    exact isExtremal_map_semilinear (σ ^ i.val).toRingEquiv
      (Lie.baseChangeGaloisEquiv k K G (σ ^ i.val))
      (Lie.baseChangeGaloisEquiv_lie k K (σ ^ i.val) G) hext
  have hWdim : Module.finrank K W ≤ 25 :=
    (Langlands.Lie.extremalOrbitDimension_of_commuting_conjugate ex
      (Lie.baseChangeGaloisEquiv_lie k K σ G) hpow x hiter hcomm).2
  have hW : W ≠ ⊤ := by
    intro htop
    rw [htop, LieSubalgebra.topEquiv.toLinearEquiv.finrank_eq] at hWdim
    exact (not_le_of_gt hdim) hWdim
  let d := p.linkedRootParametrization r
  let f := d.positive
  have hroot : p.rootDatum.root r ∈ roots p.inclusion := p.root_mem_relativeRoots r
  obtain ⟨U, i, hi, hic, _⟩ := RelativeRoot.subgroup_isSmoothConnectedClosed_of_ne_zero
    p.isSplitTorus p.inclusion (p.rootDatum.root r) hroot.1
  have hf : IsClosedSubgroup f := d.positive_represents.isClosedSubgroup hi hic
  let : Mono f.hom.hom := hf.mono_overHom
  let y := Lie.targetMapLinear f K (VectorGroup.standardEpsilon K)
  have hy : y ≠ 0 := fun h => VectorGroup.standardEpsilon_ne_zero K
    ((Lie.targetMapLinear_injective f K) (h.trans (map_zero _).symm))
  have hyroot : y ∈ weightSpace p.inclusion (p.rootDatum.root r) :=
    d.positive_equivariant.lie_range_le_weightSpace ⟨VectorGroup.standardEpsilon K, rfl⟩
  obtain ⟨ey⟩ := splitRootLieLine K GK p.isConnectedReductive p.torus p.isSplitTorus
    p.inclusion p.isMaximalTorus (p.rootDatum.root r) hroot
  have hyrank : Module.finrank K (weightSpace p.inclusion (p.rootDatum.root r)) = 1 :=
    ey.finrank_eq.symm.trans (Module.finrank_self K)
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp
    ((eq_span_singleton_of_mem_of_finrank_eq_one hyrank hr hx) ▸ hyroot)
  have hf0 : SubgroupFunctor.range f ≠ ⊥ := by
    intro hbot
    have hm : y ∈ RelativeRoot.tangentSubmodule (SubgroupFunctor.range f) :=
      ⟨(VectorGroup.standardEpsilon K).toMul.val, rfl⟩
    rw [hbot, RelativeRoot.tangentSubmodule_bot, Submodule.mem_bot] at hm
    exact hy hm
  have hGa : RelativeRoot.IsVectorGroupOfDimension Ga 1 :=
    ⟨VectorGroup.coordinates _ _, VectorGroup.isNaturalVectorCoordinates⟩
  have hLie (τ : K ≃ₐ[k] K) : RelativeRoot.tangentSubmodule
      (SubgroupFunctor.range (radicalGaloisHom f τ)) ≤ W.toSubmodule := by
    intro z hz
    obtain ⟨z₀, rfl⟩ := (Lie.baseChangeGaloisEquiv k K G τ).surjective z
    have htransport : SubgroupFunctor.range (radicalGaloisHom f τ) =
        SubgroupFunctor.galoisTransport k K G τ (SubgroupFunctor.range f) := by
      change _ = SubgroupFunctor.descentTransport _ _ _ _ _
      rw [SubgroupFunctor.descentTransport_range]
      rfl
    rw [htransport] at hz
    have hz₀ := (Lie.mem_tangentSubmodule_galoisTransport k K τ G (SubgroupFunctor.range f) z₀).mp hz
    rw [tangentSubmodule_additiveHom f hf] at hz₀
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hz₀
    change c • y = z₀ at hc
    change Lie.baseChangeGaloisEquiv k K G τ z₀ ∈ W
    rw [← hc, LinearEquiv.map_smulₛₗ, ← ha, LinearEquiv.map_smulₛₗ]
    apply W.smul_mem _ (W.smul_mem _ ?_)
    obtain ⟨i, hi⟩ := exists_quintic_power hK hσ τ
    apply LieSubalgebra.subset_lieSpan
    exact ⟨i, by change (galoisPerm k K G σ ^ i.val) x = _; rw [← map_pow, hi]; rfl⟩
  obtain ⟨D, j, hDa, hj, hD, hp, hiso, hl, hgen⟩ :=
    galoisUnipotentOrbitGeneratedSubgroup k K G hG hGani Ga f hf hGa.connectedSpace
      (VectorGroup.isUnipotent K 1) hf0 W hW hLie
  exact ⟨D, j, hDa, hj, hD, hp, hiso, hl.trans hWdim,
    isAbsolutelyAlmostSimple_of_rootOrbit_generated hK j hj hD f hf hgen
      (Lie.isExtremal_of_rootVector p hsym r hy hyroot)⟩

/-- The five Lie translates of a commuting root vector yield an isotropic
semisimple subgroup after the quintic extension. -/
theorem proper_of_commuting_rootVector_with_dimension
    (hG : IsSemisimple G) (hGani : IsAnisotropic G) (hK : Module.finrank k K = 5)
    (hdim : 25 < Lie.dimension GK) (p : SplitPinning GK)
    (hsym : ∀ a b : p.base.support, p.rootDatum.pairing a.val b.val =
      p.rootDatum.pairing b.val a.val)
    (r : p.rootIndex) {x : V} (hx : x ≠ 0) (hr : x ∈ weightSpace p.inclusion (p.rootDatum.root r))
    (σ : K ≃ₐ[k] K) (hσ : σ ≠ 1) (hcomm : ⁅x, Lie.baseChangeGaloisEquiv k K G σ x⁆ = 0) :
    ∃ (D : GroupScheme (Spec (CommRingCat.of k))) (j : D ⟶ G) (hDa : IsAffineHom D.X.hom),
      IsClosedSubgroup j ∧ IsSemisimple D ∧ SubgroupFunctor.range j ≠ ⊤ ∧
        ¬ IsAnisotropic (CategoryTheory.Functor.obj B D) ∧ @Lie.dimension k _ D hDa ≤ 25 := by
  obtain ⟨D, j, hDa, hj, hD, hp, hiso, hl, _⟩ :=
    proper_absolutelyAlmostSimple_of_commuting_rootVector hG hGani hK hdim p hsym r hx hr σ hσ
      hcomm
  exact ⟨D, j, hDa, hj, hD, hp, hiso, hl⟩

/-- A commuting root vector has a proper semisimple subgroup that becomes
isotropic after quintic extension. -/
theorem proper_of_commuting_rootVector
    (hG : IsSemisimple G) (hGani : IsAnisotropic G) (hK : Module.finrank k K = 5)
    (hdim : 25 < Lie.dimension GK) (p : SplitPinning GK)
    (hsym : ∀ a b : p.base.support, p.rootDatum.pairing a.val b.val =
      p.rootDatum.pairing b.val a.val)
    (r : p.rootIndex) {x : V} (hx : x ≠ 0) (hr : x ∈ weightSpace p.inclusion (p.rootDatum.root r))
    (σ : K ≃ₐ[k] K) (hσ : σ ≠ 1) (hcomm : ⁅x, Lie.baseChangeGaloisEquiv k K G σ x⁆ = 0) :
    ∃ (D : GroupScheme (Spec (CommRingCat.of k))) (j : D ⟶ G),
      IsClosedSubgroup j ∧ IsSemisimple D ∧ SubgroupFunctor.range j ≠ ⊤ ∧
        ¬ IsAnisotropic (CategoryTheory.Functor.obj B D) := by
  obtain ⟨D, j, _, hj, hD, hp, hiso, _⟩ :=
    proper_of_commuting_rootVector_with_dimension hG hGani hK hdim p hsym r hx hr σ hσ hcomm
  exact ⟨D, j, hj, hD, hp, hiso⟩

end RootOrbit

/-- A nonzero simply laced root vector commuting with its generator conjugate
on a quintic splitting field gives a proper semisimple subgroup that becomes isotropic. -/
def CommutingQuinticRootOrbitStatement : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K] [CharZero k]
    [FiniteDimensional k K] [IsGalois k K], Module.finrank k K = 5 →
    ∀ (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom]
      [LocallyOfFiniteType G.X.hom], IsSemisimple G → IsAnisotropic G →
      let B := GroupScheme.baseChange (algebraBaseMap k K)
      let H := B.obj G
      25 < Lie.dimension H →
      ∀ (p : SplitPinning H),
        (∀ a b : p.base.support, p.rootDatum.pairing a.val b.val =
          p.rootDatum.pairing b.val a.val) →
        ∀ (r : p.rootIndex) (x : Additive (lieKernel H K)), x ≠ 0 →
          x ∈ weightSpace p.inclusion (p.rootDatum.root r) →
          ∀ σ : K ≃ₐ[k] K, σ ≠ 1 → ⁅x, Lie.baseChangeGaloisEquiv k K G σ x⁆ = 0 →
            ∃ (D : GroupScheme (Spec (CommRingCat.of k))) (j : D ⟶ G),
              IsClosedSubgroup j ∧ IsSemisimple D ∧ SubgroupFunctor.range j ≠ ⊤ ∧
                ¬ IsAnisotropic (B.obj D)

/-- The semisimple subgroup from a commuting quintic root orbit has Lie dimension at most 25. -/
def CommutingQuinticRootOrbitWithDimensionStatement : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K] [CharZero k]
    [FiniteDimensional k K] [IsGalois k K], Module.finrank k K = 5 →
    ∀ (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom]
      [LocallyOfFiniteType G.X.hom], IsSemisimple G → IsAnisotropic G →
      let B := GroupScheme.baseChange (algebraBaseMap k K)
      let H := B.obj G
      25 < Lie.dimension H →
      ∀ (p : SplitPinning H),
        (∀ a b : p.base.support, p.rootDatum.pairing a.val b.val =
          p.rootDatum.pairing b.val a.val) →
        ∀ (r : p.rootIndex) (x : Additive (lieKernel H K)), x ≠ 0 →
          x ∈ weightSpace p.inclusion (p.rootDatum.root r) →
          ∀ σ : K ≃ₐ[k] K, σ ≠ 1 → ⁅x, Lie.baseChangeGaloisEquiv k K G σ x⁆ = 0 →
            ∃ (D : GroupScheme (Spec (CommRingCat.of k))) (j : D ⟶ G) (hDa : IsAffineHom D.X.hom),
              IsClosedSubgroup j ∧ IsSemisimple D ∧ SubgroupFunctor.range j ≠ ⊤ ∧
                ¬ IsAnisotropic (B.obj D) ∧ @Lie.dimension k _ D hDa ≤ 25

/-- The semisimple subgroup from a commuting quintic root orbit has Lie dimension at most 25
and is absolutely almost simple. -/
def CommutingQuinticRootOrbitAbsolutelyAlmostSimpleStatement : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K] [CharZero k]
    [FiniteDimensional k K] [IsGalois k K], Module.finrank k K = 5 →
    ∀ (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom]
      [LocallyOfFiniteType G.X.hom], IsSemisimple G → IsAnisotropic G →
      let B := GroupScheme.baseChange (algebraBaseMap k K)
      let H := B.obj G
      25 < Lie.dimension H →
      ∀ (p : SplitPinning H),
        (∀ a b : p.base.support, p.rootDatum.pairing a.val b.val =
          p.rootDatum.pairing b.val a.val) →
        ∀ (r : p.rootIndex) (x : Additive (lieKernel H K)), x ≠ 0 →
          x ∈ weightSpace p.inclusion (p.rootDatum.root r) →
          ∀ σ : K ≃ₐ[k] K, σ ≠ 1 → ⁅x, Lie.baseChangeGaloisEquiv k K G σ x⁆ = 0 →
            ∃ (D : GroupScheme (Spec (CommRingCat.of k))) (j : D ⟶ G) (hDa : IsAffineHom D.X.hom),
              IsClosedSubgroup j ∧ IsSemisimple D ∧ SubgroupFunctor.range j ≠ ⊤ ∧
                ¬ IsAnisotropic (B.obj D) ∧ @Lie.dimension k _ D hDa ≤ 25 ∧
                  IsAbsolutelyAlmostSimple D

theorem commutingQuinticRootOrbitWithDimension : CommutingQuinticRootOrbitWithDimensionStatement.{u} := by
  intro k K _ _ _ _ _ _ hK G _ _ hG hGani
  dsimp only
  intro hdim p hsym r x hx hr σ hσ hcomm
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  exact proper_of_commuting_rootVector_with_dimension hG hGani hK hdim p hsym r hx hr σ hσ hcomm

theorem commutingQuinticRootOrbit : CommutingQuinticRootOrbitStatement.{u} := by
  intro k K _ _ _ _ _ _ hK G _ _ hG hGani
  dsimp only
  intro hdim p hsym r x hx hr σ hσ hcomm
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  exact proper_of_commuting_rootVector hG hGani hK hdim p hsym r hx hr σ hσ hcomm

theorem commutingQuinticRootOrbitAbsolutelyAlmostSimple :
    CommutingQuinticRootOrbitAbsolutelyAlmostSimpleStatement.{u} := by
  intro k K _ _ _ _ _ _ hK G _ _ hG hGani
  dsimp only
  intro hdim p hsym r x hx hr σ hσ hcomm
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  exact proper_absolutelyAlmostSimple_of_commuting_rootVector hG hGani hK hdim p hsym r hx hr σ
    hσ hcomm

end Langlands.GroupScheme
