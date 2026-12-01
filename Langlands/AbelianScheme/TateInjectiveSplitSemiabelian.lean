import Langlands.AbelianScheme.CommutativeChevalleyProof
import Langlands.AbelianScheme.CommutativeChevalleyTateRankProof
import Langlands.AbelianScheme.SplitSemiabelianTateRankProof
import Langlands.AbelianScheme.ChevalleyQuotientTateSurjectiveProof
import Langlands.AbelianScheme.Tate.GeometricPrimeAdicRankProof
import Langlands.AbelianScheme.Tate.SplitTorusPrimeAdic
import Langlands.AbelianScheme.SemistableReductionConstruction
import Langlands.AbelianScheme.StructureCohomologyVanishing
import Langlands.AlgebraicGeometry.FieldSmoothProperConnectedGlobalFunctionsProof
import Langlands.GroupScheme.FiniteTypeMonomorphismProof
import Langlands.GroupScheme.FppfKernelFactorization
import Langlands.GroupScheme.FppfQuotientTargetSmooth
import Langlands.GroupScheme.GeometricConnectedness
import Langlands.GroupScheme.HopfPrimitiveQuotient
import Langlands.GroupScheme.NormalQuotientExistenceProof
import Langlands.GroupScheme.IdentityComponent

/-! # Semiabelian structure detected by an injective map of rational Tate modules -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.Tate.PrimeAdic

/-- A homomorphism of commutative group schemes that kills no nontrivial `p`-power torsion point
over `T` induces an injective map of rational `p`-adic Tate modules over `T`. -/
theorem rationalMap_injective_of_torsion {S : Scheme.{u}} {G H : Grp (Over S)}
    [IsCommMonObj G.X] [IsCommMonObj H.X] (T : Over S) (p : ℕ) [Fact p.Prime] (f : G ⟶ H)
    (hf : ∀ (n : ℕ) (x : T ⟶ G.X), x ^ (p ^ n) = 1 → x ≫ f.hom.hom = 1 → x = 1) :
    Function.Injective (rationalMap T p f) := by
  have hlevel : ∀ n, Function.Injective (levelMap T f (p ^ n)) := by
    intro n
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h1 : (Additive.toMul x).val = 1 := by
      apply hf n
      · exact (mem_levelGroup G T (p ^ n) _).mp (Additive.toMul x).property
      · exact congrArg (fun z => (Additive.toMul z).val) hx
    exact congrArg Additive.ofMul (Subtype.ext h1)
  have hint : Function.Injective (map T p f) := by
    intro x y hxy
    apply Subtype.ext
    funext n
    exact hlevel n (congrArg (fun z => evaluation H T p n z) hxy)
  change Function.Injective ((map T p f).baseChange ℚ_[p])
  rw [LinearMap.baseChange_eq_lTensor]
  exact Module.Flat.lTensor_preserves_injective_linearMap _ hint

end Langlands.GroupScheme.Tate.PrimeAdic

namespace Langlands.AbelianScheme

open GroupScheme

/-- Over a field, every homomorphism from a smooth connected affine group scheme to a proper
commutative group scheme is trivial. Its image is the quotient by the kernel, which is affine,
smooth and connected, and also proper because it embeds as a closed subgroup of the target; a
smooth proper connected scheme over a field with affine total space is a point. -/
theorem eq_one_of_smooth_connected_affine_of_proper
    {k : Type u} [Field k]
    {H P : GroupScheme (Spec (CommRingCat.of k))} [IsCommMonObj P.X]
    [Smooth H.X.hom] [IsAffineHom H.X.hom] [ConnectedSpace H.X.left]
    [IsProper P.X.hom] (f : H ⟶ P) : f = 1 := by
  obtain ⟨I, π, hAffine, hFiniteType, hπ⟩ :=
    normalSubgroupQuotientExistence k H (GroupScheme.kernel f) (GroupScheme.kernelι f)
      inferInstance inferInstance (kernelι_isClosedImmersion f)
      (HopfPrimitive.isNormal_range_kernelι f)
  let : IsAffineHom I.X.hom := hAffine
  let : LocallyOfFiniteType I.X.hom := hFiniteType
  let : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  let : IsAffine I.X.left := isAffine_of_isAffineHom I.X.hom
  let : QuasiCompact π.hom.hom.left := inferInstance
  let j := FppfKernelFactorization.factor f π hπ
  have hj : π ≫ j = f := FppfKernelFactorization.fac f π hπ
  let : Mono j.hom.hom := FppfKernelFactorization.mono_factor f π hπ
  let : Mono j.hom.hom.left := Over.mono_left_of_mono _
  let : IsClosedImmersion j.hom.hom.left := finiteTypeMonomorphism k I P j
  have hProper : IsProper I.X.hom := by
    rw [← Over.w j.hom.hom]
    infer_instance
  have hSmooth : Smooth I.X.hom := hπ.smooth_target
  let : ConnectedSpace I.X.left := hπ.2.1.surj.connectedSpace π.hom.hom.left.continuous
  have hSections : IsIso I.X.hom.appTop :=
    Langlands.AlgebraicGeometry.fieldSmoothProperConnectedGlobalFunctions
      k I.X.left I.X.hom hSmooth hProper (geometricallyConnected_of_connected I)
  let : IsIso I.X.hom := by
    rw [← MorphismProperty.isomorphisms.iff]
    exact (MorphismProperty.arrow_mk_iso_iff (MorphismProperty.isomorphisms Scheme)
      (arrowIsoSpecΓOfIsAffine I.X.hom)).mpr
      (inferInstanceAs (IsIso (Spec.map I.X.hom.appTop)))
  have hπUnit : π.hom.hom = (1 : H.X ⟶ I.X) := by
    apply Over.OverMorphism.ext
    apply (cancel_mono I.X.hom).mp
    exact (Over.w π.hom.hom).trans (Over.w (1 : H.X ⟶ I.X)).symm
  apply Grp.hom_ext
  rw [← hj, Grp.comp_hom_hom, hπUnit, MonObj.one_comp]
  rfl


open GroupScheme.Tate.PrimeAdic in

/-- Let `k` be an algebraically closed field and `ℓ` a prime invertible in `k`. Let `J` be a
commutative group scheme over `k`, smooth of relative dimension `d`, with a split semiabelian
presentation, and let `J'` be a smooth, quasi-compact, connected commutative group scheme over
`k` of the same relative dimension `d`. If a homomorphism `ψ : J ⟶ J'` induces an injective map
of rational `ℓ`-adic Tate modules, then `J'` also has a split semiabelian presentation.

Write `μ` for the torus rank of `J`, `q : J' ⟶ B'` for a Chevalley quotient onto an abelian
variety of dimension `a`, and `D` for the dimension of the rational Tate module of `J'`. Then
`D ≥ 2d − μ` by injectivity, `D ≥ 2a + μ` because the Tate map of `q` is surjective and its
kernel contains the image of the `μ`-dimensional Tate module of the torus of `J`, and `D ≤ d + a`
with equality only when the kernel of `q` is a torus. -/
theorem nonempty_splitSemiabelianPresentation_of_tateInjective
    {k : Type u} [Field k] [IsAlgClosed k] (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0)
    {J J' : CommGroupScheme (Spec (CommRingCat.of k))} {d : ℕ}
    (hJ : SmoothOfRelativeDimension d J.X.hom) (P : SplitSemiabelianPresentation J)
    (hJ' : SmoothOfRelativeDimension d J'.X.hom) [QuasiCompact J'.X.hom]
    [ConnectedSpace J'.X.left] (ψ : J ⟶ J')
    (hψ : Function.Injective
      (GroupScheme.Tate.PrimeAdic.rationalMap (Over.mk (𝟙 _)) ℓ (CommGroupScheme.groupHom ψ))) :
    Nonempty (SplitSemiabelianPresentation J') := by
  have : Smooth J'.X.hom := hJ'.smooth
  obtain ⟨B', q, hqs, hqsurj, hKs, hKa, hKc⟩ :=
    commutativeChevalley k J' inferInstance inferInstance inferInstance
  obtain ⟨a, ha⟩ := exists_hasRelativeDimension_of_field B'
  obtain ⟨hfin', hle, htorus⟩ := commutativeChevalleyTateRank k ℓ hℓ J' d hJ' inferInstance
    inferInstance B' a ha q hqs hqsurj hKs hKa hKc
  obtain ⟨hfin, hrank⟩ := splitSemiabelianTateRank k ℓ hℓ J d hJ P
  have hℓS : IsUnit (ℓ : Γ(Spec (CommRingCat.of k), ⊤)) := by
    have hu : IsUnit (ℓ : k) := hℓ.isUnit
    simpa using hu.map (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
  obtain ⟨-, hfinB, hrankB⟩ :=
    AbelianScheme.Tate.PrimeAdic.geometricPrimeAdicRank (Spec (CommRingCat.of k)) B' a ha ℓ hℓS k (𝟙 _)
  -- The rational Tate map of the Chevalley quotient is surjective.
  have hsurjInt := chevalleyQuotientTateSurjective k ℓ hℓ J' B' q hqs hqsurj hKs hKa hKc
  have hsurjQ : Function.Surjective (GroupScheme.Tate.PrimeAdic.rationalMap (Over.mk (𝟙 _)) ℓ (CommGroupScheme.groupHom q)) :=
    LinearMap.baseChange_surjective ℚ_[ℓ] hsurjInt
  -- The dimension of the Tate module of `J` is at most that of `J'`.
  have h1 := LinearMap.finrank_le_finrank_of_injective hψ
  -- Rank–nullity for the Tate map of the Chevalley quotient.
  have h2 := LinearMap.finrank_range_add_finrank_ker
    (GroupScheme.Tate.PrimeAdic.rationalMap (Over.mk (𝟙 _)) ℓ (CommGroupScheme.groupHom q))
  rw [LinearMap.range_eq_top.mpr hsurjQ, finrank_top] at h2
  have hrankB' : Module.finrank ℚ_[ℓ] (Rational B'.toGrp (Over.mk (𝟙 _)) ℓ) = 2 * a := hrankB
  rw [hrankB'] at h2
  -- The torus of `J` contributes `μ` independent vectors to the kernel.
  let I := ULift.{u} (Fin P.torusRank)
  obtain ⟨x, hx⟩ := exists_linearIndependent_rational_splitTorus ℓ k hℓ I
  let qJ := CommGroupScheme.groupHom P.quotientMap
  let e := SplitSemiabelianTateRank.kernelGrpIso P
  let t : splitTorus (Spec (CommRingCat.of k)) I ⟶ J'.toGrp :=
    e.inv ≫ GroupScheme.kernelι qJ ≫ CommGroupScheme.groupHom ψ
  have : IsIso e.inv.hom.hom := inferInstanceAs (IsIso ((Grp.forget _).map e.inv))
  have : Mono (e.inv ≫ GroupScheme.kernelι qJ).hom.hom := by
    rw [Grp.comp_hom_hom]
    infer_instance
  have : Mono (e.inv ≫ GroupScheme.kernelι qJ).hom.hom.left := Over.mono_left_of_mono _
  have htinj : Function.Injective (GroupScheme.Tate.PrimeAdic.rationalMap (Over.mk (𝟙 _)) ℓ t) := by
    have ht : t = (e.inv ≫ GroupScheme.kernelι qJ) ≫ CommGroupScheme.groupHom ψ :=
      (Category.assoc _ _ _).symm
    rw [ht, GroupScheme.Tate.PrimeAdic.rationalMap_comp]
    exact hψ.comp (rationalMap_injective_of_mono (Over.mk (𝟙 _)) ℓ _)
  have : IsAffineHom (splitTorus (Spec (CommRingCat.of k)) I).X.hom := isAffineHom_splitTorus_spec _ I
  have : Smooth (splitTorus (Spec (CommRingCat.of k)) I).X.hom := smooth_splitTorus I
  have htq : t ≫ CommGroupScheme.groupHom q = 1 :=
    eq_one_of_smooth_connected_affine_of_proper _
  have hker : ∀ v, GroupScheme.Tate.PrimeAdic.rationalMap (Over.mk (𝟙 _)) ℓ t v ∈
      LinearMap.ker (GroupScheme.Tate.PrimeAdic.rationalMap (Over.mk (𝟙 _)) ℓ (CommGroupScheme.groupHom q)) := by
    intro v
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← GroupScheme.Tate.PrimeAdic.rationalMap_comp, htq, rationalMap_one]
    rfl
  let φ := (GroupScheme.Tate.PrimeAdic.rationalMap (Over.mk (𝟙 _)) ℓ t).codRestrict _ hker
  have hφ : LinearMap.ker φ = ⊥ := by
    rw [LinearMap.ker_codRestrict]
    exact LinearMap.ker_eq_bot.mpr htinj
  have hμ := (hx.map' φ hφ).fintype_card_le_finrank
  have hμ' : P.torusRank ≤ Module.finrank ℚ_[ℓ]
      (LinearMap.ker (GroupScheme.Tate.PrimeAdic.rationalMap (Over.mk (𝟙 _)) ℓ (CommGroupScheme.groupHom q))) := by
    simpa [I] using hμ
  -- Counting.
  have heq : Module.finrank ℚ_[ℓ] (Rational J'.toGrp (Over.mk (𝟙 _)) ℓ) = d + a := by
    have h1' : Module.finrank ℚ_[ℓ] (Rational J.toGrp (Over.mk (𝟙 _)) ℓ) ≤
        Module.finrank ℚ_[ℓ] (Rational J'.toGrp (Over.mk (𝟙 _)) ℓ) := h1
    omega
  exact ⟨SplitSemiabelianPresentation.ofTorusKernel B' q hqs hqsurj (htorus heq)⟩

end Langlands.AbelianScheme
