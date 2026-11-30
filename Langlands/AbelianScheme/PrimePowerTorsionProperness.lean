import Langlands.AbelianScheme.CommutativeChevalleyStatement
import Langlands.AbelianScheme.RationalIsoRelativeDimensionProof
import Langlands.AbelianScheme.Tate.GeometricTorsionRankProof
import Langlands.GroupScheme.AffineCommutativeTorsionBound
import Langlands.GroupScheme.ComponentPointQuotient
import Langlands.GroupScheme.FieldSeparatedProof
import Langlands.GroupScheme.KernelTriviality
import Langlands.GroupScheme.RelativeIdentityComponent.SmoothExistenceProof
import Langlands.GroupScheme.RelativeIdentityComponentFiberComparison
import Langlands.GroupScheme.SmoothCommutativeTorsionEtale
import Langlands.GroupScheme.SmoothConnectedZeroDimensional
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.GroupTheory.Index

/-! # Proper identity components from maximal prime-power torsion growth -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianScheme

open Langlands.GroupScheme Langlands.GroupScheme.Tate

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Invertible-order rational torsion is finite for a smooth quasi-compact
commutative group over a field. -/
theorem finite_fieldLevel {k : Type u} [Field k] (G : CommGroupScheme (Spec (.of k)))
    [Smooth G.X.hom] [QuasiCompact G.X.hom] (n : ℕ) (hn : IsUnit (n : k)) :
    Finite (Level G.toGrp (Over.mk (𝟙 _)) n) := by
  let T := GroupScheme.torsion G.toGrp (n : ℤ)
  let inc := (GroupScheme.torsionι G.toGrp (n : ℤ)).hom.hom
  let : IsSeparated G.X.hom := fieldSeparated k G.toGrp
  let : IsClosedImmersion inc.left := inferInstanceAs
    (IsClosedImmersion (GroupScheme.torsionι G.toGrp (n : ℤ)).hom.hom.left)
  let : QuasiCompact T.X.hom := by rw [← Over.w inc]; infer_instance
  have hn' : IsUnit (n : Γ(Spec (.of k), ⊤)) := by
    simpa using hn.map (Scheme.ΓSpecIso (.of k)).inv.hom
  let : Etale T.X.hom := torsion_etale_of_smooth_commGroupScheme G n hn'
  let : LocallyQuasiFinite T.X.hom :=
    Langlands.AlgebraicGeometry.locallyQuasiFinite_of_etale T.X.hom
  let : IsFinite T.X.hom := IsFinite.of_locallyQuasiFinite T.X.hom
  have := Langlands.AlgebraicGeometry.FiniteEtale.finite_sections_of_isFinite T.X.hom
  let e := kernelLevelEquiv G.toGrp (Over.mk (𝟙 (Spec (.of k)))) n
  refine Finite.of_injective (fun x : Level G.toGrp (Over.mk (𝟙 _)) n =>
    (⟨(e.symm x).toMul.left, Over.w (e.symm x).toMul⟩ :
      {x : Spec (.of k) ⟶ T.X.left // x ≫ T.X.hom = 𝟙 _})) ?_
  intro x y he
  exact e.symm.injective (Over.OverMorphism.ext (congrArg Subtype.val he))

private theorem finite_componentPointQuotient {k : Type u} [Field k]
    (G : GroupScheme (Spec (.of k))) [LocallyOfFiniteType G.X.hom] [QuasiCompact G.X.hom] :
    Finite (IdentityComponent.ComponentPointQuotient G) := by
  let : IsLocallyNoetherian G.X.left := LocallyOfFiniteType.isLocallyNoetherian G.X.hom
  let : CompactSpace G.X.left := QuasiCompact.compactSpace_of_compactSpace G.X.hom
  let : DiscreteTopology (_root_.ConnectedComponents G.X.left) := by
    apply discreteTopology_iff_isOpen_singleton.mpr
    intro c
    obtain ⟨x, rfl⟩ := _root_.ConnectedComponents.surjective_coe c
    rw [← _root_.ConnectedComponents.isQuotientMap_coe.isOpen_preimage,
      connectedComponents_preimage_singleton]
    exact Langlands.AlgebraicGeometry.locallyNoetherianConnectedComponentOpen_proof G.X.left x
  let : Finite (_root_.ConnectedComponents G.X.left) := finite_of_compact_of_discrete
  exact Finite.of_injective _ (IdentityComponent.componentPointEmbedding G).injective

private theorem natCard_level_le_mul_of_kernel_lifts
    {k : Type u} [Field k] {G H : CommGroupScheme (Spec (.of k))}
    (i : H.toGrp ⟶ G.toGrp) [Mono i.hom.hom] (n : ℕ)
    {Q : Type u} [Group Q] [Finite Q] [Finite (Level H.toGrp (Over.mk (𝟙 _)) n)]
    (p : levelGroup G.toGrp (Over.mk (𝟙 _)) n →* Q)
    (h : ∀ x : levelGroup G.toGrp (Over.mk (𝟙 _)) n, p x = 1 →
      ∃ y : rationalPoints H.toGrp, y ≫ i.hom.hom = x.val) :
    Nat.card (Level G.toGrp (Over.mk (𝟙 _)) n) ≤
      Nat.card Q * Nat.card (Level H.toGrp (Over.mk (𝟙 _)) n) := by
  let R := Over.mk (𝟙 (Spec (.of k)))
  have hlift (x : p.ker) : ∃ y : Level H.toGrp R n, (Additive.toMul y).val ≫ i.hom.hom = x.val.val := by
    obtain ⟨y, hy⟩ := h x.val x.property
    have hn : y ^ n = 1 := by
      apply (cancel_mono i.hom.hom).mp
      rw [MonObj.pow_comp, hy, MonObj.one_comp]
      exact (mem_levelGroup G.toGrp R n _).mp x.val.property
    exact ⟨⟨y, (mem_levelGroup H.toGrp R n y).mpr hn⟩, hy⟩
  let s := fun x : p.ker => (hlift x).choose
  have hinj : Function.Injective s := by
    intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    exact ((hlift x).choose_spec).symm.trans
      ((congrArg (fun z => (Additive.toMul z).val ≫ i.hom.hom) hxy).trans (hlift y).choose_spec)
  have hker : Nat.card p.ker ≤ Nat.card (Level H.toGrp R n) :=
    Nat.card_le_card_of_injective _ hinj
  have hq : Nat.card p.range ≤ Nat.card Q := Nat.card_le_card_of_injective _ Subtype.val_injective
  change Nat.card (levelGroup G.toGrp R n) ≤ _
  rw [← Subgroup.card_ker_mul_card_range p, Nat.mul_comm (Nat.card p.ker)]
  exact Nat.mul_le_mul hq hker

private theorem isClosedImmersion_fieldIdentity {k : Type u} [Field k]
    {G H : GroupScheme (Spec (.of k))} {i : H ⟶ G}
    (hi : IsRelativeIdentityComponent G i) : IsClosedImmersion i.hom.hom.left := by
  let : IsOpenImmersion i.hom.hom.left := hi.isOpenImmersion
  apply IsClosedImmersion.of_isPreimmersion
  let s : Spec (.of k) := IsLocalRing.closedPoint k
  have hs : ({s} : Set (Spec (.of k))) = Set.univ := Set.eq_univ_of_forall fun x =>
    Set.mem_singleton_iff.mpr (Subsingleton.elim x s)
  have hc := RelativeIdentityComponent.isClosed_inter_fiber_range_inclusion G i hi s
    (by rw [hs]; exact isClosed_univ)
  simpa only [hs, Set.preimage_univ, Set.inter_univ] using hc

private theorem gap_forces_zero {ℓ d a c C : ℕ} (hℓ : 1 < ℓ) (hd : d = c + a)
    (h : ∀ ν : ℕ, (ℓ ^ ν) ^ (2 * d) ≤ C * (ℓ ^ ν) ^ (2 * a + c)) : c = 0 := by
  by_contra hc
  let n := ℓ ^ C
  have hn : 0 < n := Nat.pow_pos (by omega)
  have hC : n ^ (2 * d) ≤ C * n ^ (2 * a + c) := h C
  rw [show 2 * d = c + (2 * a + c) by omega, pow_add] at hC
  have hle : n ^ c ≤ C := Nat.le_of_mul_le_mul_right hC (Nat.pow_pos hn)
  have hnc : n ≤ n ^ c := by
    simpa only [pow_one] using Nat.pow_le_pow_right hn (show 1 ≤ c by omega)
  exact (Nat.lt_pow_self hℓ : C < ℓ ^ C).not_ge (hnc.trans hle)

/-- The growth of rational prime-power torsion forces the connected component
of a smooth field group to be proper, using Chevalley's quotient theorem. -/
theorem exists_proper_identity_of_primePowerTorsion
    (chevalley : CommutativeChevalleyStatement.{u})
    {k : Type u} [Field k] [IsAlgClosed k] (G : CommGroupScheme (Spec (.of k)))
    [QuasiCompact G.X.hom] {d ℓ : ℕ} (hd : SmoothOfRelativeDimension d G.X.hom)
    (hℓ : 1 < ℓ) (hu : IsUnit (ℓ : k))
    (h : ∀ ν : ℕ, (ℓ ^ ν) ^ (2 * d) ≤
      Nat.card (Level G.toGrp (Over.mk (𝟙 _)) (ℓ ^ ν))) :
    ∃ (J : CommGroupScheme (Spec (.of k))) (i : J ⟶ G),
      IsRelativeIdentityComponent G.toGrp (CommGroupScheme.groupHom i) ∧ IsProper J.X.hom := by
  let S := Spec (.of k)
  let R := Over.mk (𝟙 S)
  let : Smooth G.X.hom := hd.smooth
  obtain ⟨H, i, hi, hH, hgeom⟩ := RelativeIdentityComponent.smoothExistence S G.toGrp hd.smooth
  let : IsOpenImmersion i.hom.hom.left := hi.isOpenImmersion
  let : IsClosedImmersion i.hom.hom.left := isClosedImmersion_fieldIdentity hi
  let : Mono i.hom.hom := Over.mono_of_mono_left _
  let : GeometricallyConnected H.X.hom := hgeom
  let : ConnectedSpace H.X.left := GeometricallyConnected.connectedSpace_of_subsingleton
    (f := H.X.hom)
  have hcomm : IsCommMonObj H.X := by
    apply (isCommMonObj_iff_isMulCommutative _).mpr
    intro U
    refine ⟨⟨fun x y => ?_⟩⟩
    apply (cancel_mono i.hom.hom).mp
    rw [MonObj.mul_comp, MonObj.mul_comp, mul_comm]
  let J : CommGroupScheme S := { H with comm := hcomm }
  let iJ : J ⟶ G := Additive.ofMul i
  refine ⟨J, iJ, hi, ?_⟩
  let : Smooth J.X.hom := hH
  let : ConnectedSpace J.X.left := inferInstanceAs (ConnectedSpace H.X.left)
  have hiw : i.hom.hom.left ≫ G.X.hom = J.X.hom := Over.w i.hom.hom
  let : QuasiCompact J.X.hom := by rw [← hiw]; infer_instance
  have hdJ : SmoothOfRelativeDimension d J.X.hom := by
    rw [← hiw]
    let : SmoothOfRelativeDimension d G.X.hom := hd
    simpa only [zero_add] using
      (inferInstance : SmoothOfRelativeDimension (0 + d) (i.hom.hom.left ≫ G.X.hom))
  have hiRange := IdentityComponent.range_eq_identitySet G.toGrp i
  let C := IdentityComponent.ComponentPointQuotient G.toGrp
  let : Finite C := finite_componentPointQuotient G.toGrp
  obtain ⟨A, q, hq, hsurj, hKs, hKa, hKc⟩ := chevalley k J hH inferInstance inferInstance
  let Q := CommGroupScheme.hom q
  let f := CommGroupScheme.groupHom q
  let K := CommGroupScheme.kernel q
  let : IsAffineHom K.X.hom := hKa
  let : ConnectedSpace K.X.left := hKc
  let : Smooth K.X.hom := hKs
  let : Smooth Q := hq
  let : Surjective Q := hsurj
  obtain ⟨a, ha⟩ := Langlands.AlgebraicGeometry.smoothConnectedRelativeDimension
    _ _ A.X.hom inferInstance (GeometricallyConnected.connectedSpace_of_subsingleton (f := A.X.hom))
  obtain ⟨c, hc⟩ := Langlands.AlgebraicGeometry.smoothConnectedRelativeDimension
    _ _ Q hq inferInstance
  have hcK : SmoothOfRelativeDimension c K.X.hom :=
    MorphismProperty.of_isPullback (GroupScheme.kernel_isPullback_scheme f) hc
  have hca : SmoothOfRelativeDimension (c + a) J.X.hom := by
    have hw : Q ≫ A.X.hom = J.X.hom := Over.w f.hom.hom
    rw [← hw]
    let : SmoothOfRelativeDimension c Q := hc
    let : SmoothOfRelativeDimension a A.X.hom := ha
    infer_instance
  have heq : d = c + a := RationalIsoRelativeDimension.relDim_unique_of_field _ hdJ hca
  have hgrowth (ν : ℕ) : (ℓ ^ ν) ^ (2 * d) ≤ Nat.card C * (ℓ ^ ν) ^ (2 * a + c) := by
    let n := ℓ ^ ν
    have hn : 0 < n := Nat.pow_pos (by omega)
    have hnUnit : IsUnit (n : k) := by
      change IsUnit ((ℓ ^ ν : ℕ) : k)
      rw [Nat.cast_pow]
      exact hu.pow _
    let : Finite (Level J.toGrp R n) := finite_fieldLevel J n hnUnit
    let : Finite (levelGroup A.toGrp R n) := finite_fieldLevel A.toCommGroupScheme n hnUnit
    let : Finite (Level K.toGrp R n) := finite_fieldLevel K n hnUnit
    let π := (IdentityComponent.componentPointProjection G.toGrp).comp
      (levelGroup G.toGrp R n).subtype
    have h1 := natCard_level_le_mul_of_kernel_lifts (H := J) (G := G) i n π (by
      intro x hx
      apply (IdentityComponent.mem_rationalIdentityKernel_iff_lift G.toGrp i hiRange x.val).mp
      have hx' : x.val ∈ (IdentityComponent.componentPointProjection G.toGrp).ker := hx
      rwa [IdentityComponent.ker_componentPointProjection] at hx')
    let qn : levelGroup J.toGrp R n →* levelGroup A.toGrp R n :=
      (levelMap R f n).toMultiplicative
    let inc := GroupScheme.kernelι f
    have h2 := natCard_level_le_mul_of_kernel_lifts (H := K) (G := J) inc n qn (by
      intro x hx
      let z : ((yonedaGrp.map f).app (.op R)).hom.ker := ⟨x.val, congrArg Subtype.val hx⟩
      refine ⟨(kernelPointsEquiv f R).symm z, ?_⟩
      exact congrArg Subtype.val ((kernelPointsEquiv f R).apply_symm_apply z))
    have huA : IsUnit (n : Γ(S, ⊤)) := by
      simpa using hnUnit.map (Scheme.ΓSpecIso (.of k)).inv.hom
    have haCount := (Tate.geometricTorsionRank S A a ha n hn huA k (𝟙 S)).2
    have hcBound := natCard_level_le_pow_of_smooth_connected_affine K hcK n hnUnit.ne_zero
    calc
      _ ≤ Nat.card (Level G.toGrp R n) := h ν
      _ ≤ Nat.card C * Nat.card (Level J.toGrp R n) := h1
      _ ≤ Nat.card C * (Nat.card (Level A.toGrp R n) * Nat.card (Level K.toGrp R n)) :=
        Nat.mul_le_mul_left _ h2
      _ ≤ Nat.card C * n ^ (2 * a + c) := by
        rw [haCount, pow_add]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcBound)
  have hz : c = 0 := gap_forces_zero hℓ heq hgrowth
  let : Etale K.X.hom := (Etale.iff_smoothOfRelativeDimension_zero _).mpr (hz ▸ hcK)
  let : IsIso K.X.hom := Langlands.AlgebraicGeometry.isIso_of_connected_etale_section
    K.X.hom η[K.X].left η[K.X].w
  let : Mono f.hom.hom := mono_of_kernel_hom_isIso f
  let : Mono Q := inferInstanceAs (Mono f.hom.hom.left)
  let : IsOpenImmersion Q := IsOpenImmersion.of_flat_of_mono Q
  let : IsIso Q := (isIso_iff_isOpenImmersion_and_surjective Q).mpr ⟨inferInstance, hsurj⟩
  have hw : Q ≫ A.X.hom = J.X.hom := Over.w f.hom.hom
  rw [← hw]
  infer_instance

end Langlands.AbelianScheme
