import Langlands.GroupScheme.Reductive.SimplyConnectedPinnedModel
import Langlands.GroupScheme.Reductive.AffinePinnedScalarExtension
import Langlands.GroupScheme.Reductive.PidSplitRootDatum
import Langlands.GroupScheme.Reductive.AffineSplitIsogenyTheoremProof
import Langlands.GroupScheme.Reductive.AffineSplitSurjectionFieldIsogeny
import Langlands.GroupScheme.Reductive.FibrewiseCentralIsogenyProof
import Langlands.GroupScheme.Reductive.SplitSemisimplicity
import Langlands.GroupScheme.ChevalleyIntegral.Existence
import Langlands.LinearAlgebra.RootDatumBaseExists

/-! # Simply connected central covers of pinned affine models -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.GroupScheme

open Langlands.LinearAlgebra

namespace PinnedSimplyConnectedCover

section Lattice

variable {κ X Y κ₂ X₂ Y₂ : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup X₂] [AddCommGroup Y₂]

/-- Finiteness of the coweight lattice modulo the coroot lattice is invariant under
equivalence of root data. -/
theorem finite_quotient_corootSpan_of_equiv
    {P : RootDatum κ X Y} {Q : RootDatum κ₂ X₂ Y₂} (e : RootPairing.Equiv P Q)
    (h : Finite (Y ⧸ P.corootSpan ℤ)) : Finite (Y₂ ⧸ Q.corootSpan ℤ) := by
  let E : Y₂ ≃ₗ[ℤ] Y := LinearEquiv.ofBijective e.toHom.coweightMap e.bijective_coweightMap
  have hmap : (Q.corootSpan ℤ).map (E : Y₂ →ₗ[ℤ] Y) = P.corootSpan ℤ := by
    change (Q.corootSpan ℤ).map e.toHom.coweightMap = P.corootSpan ℤ
    rw [Submodule.map_span, ← Set.range_comp, e.toHom.coroot_coweightMap,
      e.toHom.indexEquiv.symm.surjective.range_comp]
  exact Finite.of_equiv _ (Submodule.Quotient.equiv _ _ E hmap).symm.toEquiv

variable [Finite κ] [Finite κ₂] [Module.Finite ℤ X] [Module.Finite ℤ Y]
  [Module.Finite ℤ X₂] [Module.Finite ℤ Y₂]
  {P : RootDatum κ X Y} {Q : RootDatum κ₂ X₂ Y₂} [P.IsReduced] [Q.IsReduced]

/-- Over a torsion-free target weight lattice, the weight map of a root-datum isogeny
determines its root factors: an isogeny with the same weight map as a central one is
central. -/
theorem isCentral_of_weightMap_eq [NoZeroSMulDivisors ℤ X₂] {p q : ℕ}
    (f : RootDatumIsogeny p P Q) (g : RootDatumIsogeny q P Q)
    (hw : f.weightMap = g.weightMap) (hg : g.IsCentral) : f.IsCentral := by
  intro i
  have h1 := f.root_weightMap i
  rw [hw, g.root_weightMap i, hg i, Nat.cast_one, one_smul] at h1
  set a := g.indexEquiv i
  set b := f.indexEquiv i
  set n : ℕ := f.rootFactor i with hn
  have hpos : 0 < n := f.rootFactor_pos i
  have hdep : ¬ LinearIndependent ℤ ![Q.root b, Q.root a] := by
    rw [LinearIndependent.pair_iff]
    intro h
    have := (h (n : ℤ) (-1) (by rw [neg_one_smul, ← h1, add_neg_cancel])).1
    omega
  have ha0 : Q.root a ≠ 0 := Q.ne_zero a
  rcases RootPairing.IsReduced.eq_or_eq_neg (P := Q) b a hdep with h | h
  · rw [h] at h1
    have h2 : ((n : ℤ) - 1) • Q.root a = 0 := by
      rw [sub_smul, one_smul, ← h1, sub_self]
    rcases smul_eq_zero.mp h2 with h3 | h3
    · omega
    · exact absurd h3 ha0
  · rw [h, smul_neg] at h1
    have h2 : ((n : ℤ) + 1) • Q.root a = 0 := by
      rw [add_smul, one_smul]
      nth_rewrite 2 [h1]
      exact add_neg_cancel _
    rcases smul_eq_zero.mp h2 with h3 | h3
    · omega
    · exact absurd h3 ha0

end Lattice

section FieldRealization

open CoordinateRootDatum AffineSplitSurjection

variable {I I' J J' : Type u} [Fintype I] [Fintype I'] [Finite J] [Finite J']
  {k : Type u} [Field k]
  {P : RootDatum J (I → ℤ) (I → ℤ)} {Q : RootDatum J' (I' → ℤ) (I' → ℤ)}
  [P.IsReduced] [Q.IsReduced]
  [Module.Finite ℤ (characterLattice (splitTorus.commGroupScheme (Spec (CommRingCat.of k)) I))]
  [Module.Finite ℤ
    (cocharacterLattice (splitTorus.commGroupScheme (Spec (CommRingCat.of k)) I))]
  [Module.Finite ℤ (characterLattice (splitTorus.commGroupScheme (Spec (CommRingCat.of k)) I'))]
  [Module.Finite ℤ
    (cocharacterLattice (splitTorus.commGroupScheme (Spec (CommRingCat.of k)) I'))]

/-- Transporting a root-datum isogeny of field realizations back to the coordinate root data
does not change its root factors, so centrality of the transport gives centrality of the
original isogeny. -/
theorem isCentral_of_isCentral_ofFieldRealization {p : ℕ}
    [(fieldRealization k P).IsReduced] [(fieldRealization k Q).IsReduced]
    (f : RootDatumIsogeny p (fieldRealization k Q) (fieldRealization k P))
    (h : (ofFieldRealization f).IsCentral) : f.IsCentral := by
  intro j
  have hj := h ((fieldRealizationEquiv k Q).toHom.indexEquiv.symm j)
  change (1 * f.rootFactor ((fieldRealizationEquiv k Q).toHom.indexEquiv
    ((fieldRealizationEquiv k Q).toHom.indexEquiv.symm j))) * 1 = 1 at hj
  simpa using hj

end FieldRealization

section Field

open CoordinateRootDatum AffineSplitSurjection

variable {R : Type u} [CommRing R] {G H : GroupScheme (Spec (CommRingCat.of R))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {I I' : Type u} [Fintype I] [Fintype I']
  {i : splitTorus (Spec (CommRingCat.of R)) I ⟶ G}
  {i' : splitTorus (Spec (CommRingCat.of R)) I' ⟶ H}
  {J J' : Type u} [Finite J] [Finite J']
  {P : RootDatum J (I → ℤ) (I → ℤ)} {Q : RootDatum J' (I' → ℤ) (I' → ℤ)}
  [P.IsReduced] [Q.IsReduced]

/-- **Field fibres of a split surjection with a central root-datum isogeny.** Let `φ : G ⟶ H`
be a quasi-finite surjection of split reductive groups carrying the split maximal torus of `G`
into that of `H` by a torus map `τ` whose action on characters is the weight map of a central
root-datum isogeny `g`. Then on every field-valued fibre `φ` is a central isogeny. -/
theorem isCentralIsogeny_baseChange_of_field
    (hG : IsReductive G) (hH : IsReductive H)
    (hmax : IsFibrewiseMaximalTorus
      (T := splitTorus.commGroupScheme (Spec (CommRingCat.of R)) I) i)
    (hP : IsFibrewiseRootDatumOf I G i P)
    (hmax' : IsFibrewiseMaximalTorus
      (T := splitTorus.commGroupScheme (Spec (CommRingCat.of R)) I') i')
    (hQ : IsFibrewiseRootDatumOf I' H i' Q)
    {φ : G ⟶ H}
    {τ : splitTorus (Spec (CommRingCat.of R)) I ⟶ splitTorus (Spec (CommRingCat.of R)) I'}
    (hφ : LocallyQuasiFinite φ.hom.hom.left) (hsurj : Surjective φ.hom.hom.left)
    (hsq : i ≫ φ = τ ≫ i')
    {q : ℕ} (g : RootDatumIsogeny q Q P) (hg : g.IsCentral)
    (hτ : ∀ (U : Over (Spec (CommRingCat.of R)))
      (x : U ⟶ (splitTorus (Spec (CommRingCat.of R)) I).X) (m : I' → ℤ),
        ∏ j', splitTorus.pointsEquiv I' U (x ≫ τ.hom.hom) j' ^ m j' =
          ∏ j, splitTorus.pointsEquiv I U x j ^ g.weightMap m j)
    (k : Type u) [Field k] [Algebra R k] :
    IsCentralIsogeny ((baseChange (algebraBaseMap R k)).map φ) := by
  have := hG.smooth
  have := hH.smooth
  let b := algebraBaseMap R k
  let Gk := (baseChange b).obj G
  let Hk := (baseChange b).obj H
  let φk : Gk ⟶ Hk := (baseChange b).map φ
  have hGk : IsConnectedReductive Gk := hG.isConnectedReductive_baseChange b
  have hHk : IsConnectedReductive Hk := hH.isConnectedReductive_baseChange b
  have hT : IsSplitTorus (splitTorus.commGroupScheme (Spec (CommRingCat.of k)) I).toGrp :=
    isSplitTorus_splitTorus I
  have hT' : IsSplitTorus (splitTorus.commGroupScheme (Spec (CommRingCat.of k)) I').toGrp :=
    isSplitTorus_splitTorus I'
  have := hT.finite_characterLattice
  have := hT.finite_cocharacterLattice
  have := hT'.finite_characterLattice
  have := hT'.finite_cocharacterLattice
  -- `φ` becomes an isogeny over `k`.
  have hpb := baseChange_map_isPullback b φ
  have : QuasiCompact φ.hom.hom.left := by
    have : QuasiCompact (φ.hom.hom.left ≫ H.X.hom) := by
      rw [Over.w φ.hom.hom]
      infer_instance
    exact QuasiCompact.of_comp φ.hom.hom.left H.X.hom
  have : QuasiCompact φk.hom.hom.left := MorphismProperty.of_isPullback hpb.flip inferInstance
  have : LocallyQuasiFinite φk.hom.hom.left := MorphismProperty.of_isPullback hpb.flip hφ
  have : Surjective φk.hom.hom.left := MorphismProperty.of_isPullback hpb.flip hsurj
  have : LocallyOfFiniteType Gk.X.hom := by
    change LocallyOfFiniteType (pullback.snd G.X.hom b)
    infer_instance
  have : QuasiCompact Gk.X.hom := by
    change QuasiCompact (pullback.snd G.X.hom b)
    infer_instance
  have : Smooth Hk.X.hom := by
    change Smooth (pullback.snd H.X.hom b)
    infer_instance
  have : Flat φk.hom.hom.left := flat_of_surjective φk
  have hisog : IsIsogeny φk := isogeny_of_quasiFinite_flat_surjective_over_field φk
  -- The torus square over `k`.
  let t := baseChangeTorusHom b τ
  have hsqk : splitTorus.baseChangeHom (K := k) G I i ≫ φk =
      CommGroupScheme.groupHom t ≫ splitTorus.baseChangeHom (K := k) H I' i' := by
    change ((splitTorus.baseChangeIso b I).inv ≫ (baseChange b).map i) ≫ (baseChange b).map φ =
      ((splitTorus.baseChangeIso b I).inv ≫ (baseChange b).map τ ≫
        (splitTorus.baseChangeIso b I').hom) ≫
        (splitTorus.baseChangeIso b I').inv ≫ (baseChange b).map i'
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp, hsq]
  have := isReduced_fieldRealization k P
  have := isReduced_fieldRealization k Q
  obtain ⟨-, f, hf, -, hcent, -⟩ := isogenyRootDatum k Gk Hk hGk hHk
    (splitTorus.commGroupScheme (Spec (CommRingCat.of k)) I)
    (splitTorus.commGroupScheme (Spec (CommRingCat.of k)) I') hT hT'
    (splitTorus.baseChangeHom (K := k) G I i) (splitTorus.baseChangeHom (K := k) H I' i')
    (splitTorus.isMaximalTorus_baseChangeHom_of_fibrewise I G i hmax k)
    (splitTorus.isMaximalTorus_baseChangeHom_of_fibrewise I' H i' hmax' k)
    φk t hisog hsqk J J' (fieldRealization k P) (fieldRealization k Q) (hP.field k) (hQ.field k)
  have hw : (ofFieldRealization f).weightMap = g.weightMap :=
    ofFieldRealization_weightMap f g.weightMap fun m => by
      rw [hf]
      exact baseChangeTorusHom_exponentCharacter b τ (V := ⊤) (Scheme.Hom.preimage_top _)
        (fun U _ => hτ U) m
  exact hcent.mpr (isCentral_of_isCentral_ofFieldRealization f
    (isCentral_of_weightMap_eq _ g hw hg))

end Field

section Maximality

/-- A coordinate split torus that is maximal on every field-valued fibre, in the form of the
canonical base-changed torus map, is fibrewise maximal. -/
theorem isFibrewiseMaximalTorus_of_field {R : Type u} [CommRing R] (I : Type u) [Fintype I]
    (G : GroupScheme (Spec (CommRingCat.of R)))
    (i : splitTorus (Spec (CommRingCat.of R)) I ⟶ G)
    (h : ∀ (k : Type u) [Field k] [Algebra R k],
      IsMaximalTorus (T := splitTorus.commGroupScheme (Spec (CommRingCat.of k)) I)
        (splitTorus.baseChangeHom (K := k) G I i)) :
    IsFibrewiseMaximalTorus (T := splitTorus.commGroupScheme (Spec (CommRingCat.of R)) I) i := by
  intro s
  let k := (Spec (CommRingCat.of R)).residueField s
  let : Algebra R k :=
    (Spec.preimage ((Spec (CommRingCat.of R)).fromSpecResidueField s)).hom.toAlgebra
  have hb : algebraBaseMap R k = (Spec (CommRingCat.of R)).fromSpecResidueField s :=
    Spec.map_preimage _
  have hk := IsMaximalTorus.iso_comp
    (T := splitTorus.commGroupScheme (Spec (CommRingCat.of k)) I)
    (T' := (CommGroupScheme.baseChange (algebraBaseMap R k)).obj
      (splitTorus.commGroupScheme _ I))
    (splitTorus.baseChangeIso (algebraBaseMap R k) I) (h k)
  rw [← hb]
  simpa only [splitTorus.baseChangeHom, Iso.hom_inv_id_assoc] using hk

end Maximality

end PinnedSimplyConnectedCover

namespace AffinePinnedModel

open PinnedSimplyConnectedCover

/-- On a pinned affine model, semisimplicity of one geometric fibre forces the constant
coroots to span a sublattice of finite index in the coordinate cocharacter lattice. -/
theorem finite_corootSpan_quotient_of_isSemisimple (M : AffinePinnedModel.{u}) (s : M.base)
    (hs : IsSemisimple (geometricFiber M.group s)) :
    Finite ((M.coordinates → ℤ) ⧸ M.rootDatum.corootSpan ℤ) := by
  let K := AlgebraicClosure (M.base.residueField s)
  let : Algebra M.ring K := (Spec.preimage (geometricPoint M.base s)).hom.toAlgebra
  have hb : algebraBaseMap M.ring K = geometricPoint M.base s := Spec.map_preimage _
  let : Smooth M.group.X.hom := M.reductive.smooth
  let H := (baseChange (algebraBaseMap M.ring K)).obj M.group
  let T := splitTorus.commGroupScheme (Spec (CommRingCat.of K)) M.coordinates
  let i := splitTorus.baseChangeHom (K := K) M.group M.coordinates M.inclusion
  let P := CoordinateRootDatum.fieldRealization K M.rootDatum
  have hH : IsConnectedReductive H := M.reductive.isConnectedReductive_algebraMap K
  have hmax : IsMaximalTorus (T := T) i :=
    splitTorus.isMaximalTorus_baseChangeHom_of_fibrewise
      M.coordinates M.group M.inclusion M.maximal K
  have hP : IsRootDatumOf i P := M.fibrewiseRootDatum.field K
  have hsH : IsSemisimple H := by
    change IsSemisimple ((baseChange (algebraBaseMap M.ring K)).obj M.group)
    rw [hb]
    exact hs
  have hfin := (splitSemisimpleRootDatum K H hH T
    (isSplitTorus_splitTorus M.coordinates) i hmax M.rootIndex P hP).2.mp hsH
  exact finite_quotient_corootSpan_of_equiv
    (CoordinateRootDatum.fieldRealizationEquiv K M.rootDatum).symm hfin

/-- **Simply connected central covers of pinned affine models.** If every geometric fibre of
the group of a pinned affine model is semisimple, the group receives a central isogeny from a
reductive group scheme with simply connected geometric fibres. The cover is the scalar
extension of an integral Chevalley group whose root datum is the simply connected root datum
of the model. -/
theorem exists_simplyConnectedCentralCover (M : AffinePinnedModel.{u})
    (hss : ∀ s, IsSemisimple (geometricFiber M.group s)) :
    ∃ (C : GroupScheme M.base) (π : C ⟶ M.group),
      IsReductive C ∧ IsFibrewiseSimplyConnected C ∧ IsCentralIsogeny π := by
  classical
  by_cases hne : Nonempty M.base
  swap
  · exact ⟨M.group, 𝟙 _, M.reductive, fun s => (hne ⟨s⟩).elim, isCentralIsogeny_id _⟩
  obtain ⟨s⟩ := hne
  have hfin := M.finite_corootSpan_quotient_of_isSemisimple s (hss s)
  let := M.reductive.isAffineHom
  have : Finite M.rootIndex := M.fibrewiseRootDatum.finite
  have : M.rootDatum.IsReduced := M.fibrewiseRootDatum.isReduced
  -- An integral Chevalley group with the simply connected root datum of the model.
  obtain ⟨G₀, hG₀, I₀, _, i₀, Q, hi₀, ⟨e⟩, hfield₀, hQ₀⟩ :=
    chevalleyIntegralExistence M.rootIndex (Module.Dual ℤ (M.rootDatum.corootSpan ℤ))
      (M.rootDatum.corootSpan ℤ) (SimplyConnectedRootDatum.rootDatum M.rootDatum) inferInstance
  let := hG₀.isAffineHom
  have hmax₀ : IsFibrewiseMaximalTorus (T := splitTorus.commGroupScheme _ I₀) i₀ :=
    isFibrewiseMaximalTorus_of_field I₀ G₀ i₀ hfield₀
  have hlines₀ := fun α => pidRootWeightSpace_nonempty_linearEquiv G₀ hG₀ I₀ i₀ hmax₀ Q hQ₀ α
  have : Q.IsReduced := hQ₀.isReduced
  let : Fintype M.rootIndex := Fintype.ofFinite _
  let N₀ : AffinePinnedModel.{u} :=
    { ring := ULift.{u} ℤ
      group := G₀
      reductive := hG₀
      coordinates := I₀
      inclusion := i₀
      closed := hi₀
      maximal := hmax₀
      rootIndex := M.rootIndex
      rootDatum := Q
      fibrewiseRootDatum := hQ₀
      rootLines := hlines₀
      basis := RootDatumBase.base Q
      pinning := fun a => (Classical.choice (hlines₀ a)).symm }
  let : Algebra (ULift.{u} ℤ) M.ring :=
    ((Int.castRingHom M.ring).comp (ULift.ringEquiv : ULift.{u} ℤ ≃+* ℤ).toRingHom).toAlgebra
  let N := N₀.scalarExtension M.ring
  have : Finite N.rootIndex := N.fibrewiseRootDatum.finite
  have : N.rootDatum.IsReduced := N.fibrewiseRootDatum.isReduced
  -- The cover is fibrewise simply connected.
  have hQtop : Q.corootSpan ℤ = ⊤ :=
    SimplyConnectedRootDatum.corootSpan_eq_top_of_equiv e
      (SimplyConnectedRootDatum.corootSpan_rootDatum M.rootDatum)
  have hsc : IsFibrewiseSimplyConnected N.group :=
    N.isFibrewiseSimplyConnected_of_corootSpan_eq_top hQtop
  -- The central root-datum isogeny from the model's root datum to the simply connected one.
  let F : RootPairing.Hom M.rootDatum Q :=
    e.toHom.comp (SimplyConnectedRootDatum.toRootDatum M.rootDatum)
  have hFw : Function.Injective F.weightMap :=
    e.bijective_weightMap.injective.comp
      (SimplyConnectedRootDatum.injective_toRootDatum_weightMap M.rootDatum hfin)
  have hFc : Function.Injective F.coweightMap :=
    (SimplyConnectedRootDatum.injective_toRootDatum_coweightMap M.rootDatum).comp
      e.bijective_coweightMap.injective
  let f : RootDatumIsogeny 1 M.rootDatum Q := RootDatumIsogeny.ofHom (Or.inl rfl) F hFw hFc
  have hfc : f.IsCentral := RootDatumIsogeny.ofHom_isCentral _ F hFw hFc
  obtain ⟨φ, τ, hisog, hsq, hτ⟩ := affineSplitIsogenyTheorem M.ring N.group M.group
    N.reductive M.reductive I₀ M.coordinates N.inclusion M.inclusion M.rootIndex M.rootIndex
    Q M.rootDatum N.closed N.maximal N.fibrewiseRootDatum N.rootLines
    M.closed M.maximal M.fibrewiseRootDatum M.rootLines 1 f (fun j h => (h (hfc j)).elim)
  refine ⟨N.group, φ, N.reductive, hsc, ?_⟩
  have : IsFinite φ.hom.hom.left := hisog.1
  have hlqf : LocallyQuasiFinite φ.hom.hom.left := by
    set_option synthInstance.maxHeartbeats 400000 in infer_instance
  have hsurj : Surjective φ.hom.hom.left := hisog.2.2
  refine (reductiveFibrewiseCentralIsogeny M.base N.group M.group N.reductive M.reductive φ
    hsurj).mpr fun t => ?_
  let k := M.base.residueField t
  let : Algebra M.ring k := (Spec.preimage (M.base.fromSpecResidueField t)).hom.toAlgebra
  have hb : algebraBaseMap M.ring k = M.base.fromSpecResidueField t := Spec.map_preimage _
  let : Algebra N.ring k := (inferInstance : Algebra M.ring k)
  have hk := isCentralIsogeny_baseChange_of_field N.reductive M.reductive N.maximal
    N.fibrewiseRootDatum M.maximal M.fibrewiseRootDatum hlqf hsurj hsq f hfc hτ k
  change IsCentralIsogeny ((baseChange (algebraBaseMap M.ring k)).map φ) at hk
  rw [hb] at hk
  exact ⟨hk.kernel_isFinite, hk.isCentral_kernelι⟩

end AffinePinnedModel

end Langlands.GroupScheme
