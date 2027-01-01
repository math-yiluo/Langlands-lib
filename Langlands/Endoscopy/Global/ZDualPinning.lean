import Langlands.Endoscopy.Global.KernelCharacter
import Langlands.GroupScheme.AffineCartierSmoothProof
import Langlands.GroupScheme.Lie.SubgroupEqualityProof
import Langlands.GroupScheme.Rational.RootKernelIdentityWeights
import Langlands.GroupScheme.Reductive.SplitIsogenySimpleRootRigidityProof
import Langlands.GroupScheme.AlgebraicFundamentalGroupConjugators
import Langlands.Stabilization.Elliptic.DualModelProof
import Langlands.Stabilization.Elliptic.DualRealization.Pinning
import Langlands.Stabilization.Elliptic.DualRealization.Transport
import Langlands.Stabilization.Elliptic.DualRealization.WeylTransport

/-! # A splitting of the matrix L-group of a quasi-split group -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard Langlands.Ngo
open Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter
open Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup
open Langlands.GroupScheme.SplitExistence.ChevalleyData
open Langlands.Stabilization.Elliptic Langlands.Stabilization.Elliptic.DualModelConstruction
open Multiplicative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.Global.ZDual

section RootMaps

open SplitIsogenySimpleRootRigidity

local instance : IsAffineHom (Gak ℂ).X.hom := (gak_geometry ℂ).2.1

private theorem linear_ext_generator {X Y : Type} [AddCommMonoid X] [AddCommMonoid Y]
    [Module ℂ X] [Module ℂ Y] (e : ℂ ≃ₗ[ℂ] X) (f g : X →ₗ[ℂ] Y)
    (h : f (e 1) = g (e 1)) (x : X) : f x = g x := by
  obtain ⟨r, rfl⟩ := e.surjective x
  have he : f.comp e.toLinearMap = g.comp e.toLinearMap := LinearMap.ext_ring h
  exact LinearMap.congr_fun he r

/-- Over the complex numbers an additive one-parameter subgroup is determined by
its derivative. Apply Cartier smoothness and the Lie criterion to the equalizer. -/
theorem ga_hom_ext {G : GroupScheme (Spec (CommRingCat.of ℂ))} [IsAffineHom G.X.hom]
    (f g : Gak ℂ ⟶ G)
    (h : Lie.targetMapLinear f (CommRingCat.of ℂ) (VectorGroup.standardEpsilon ℂ) =
      Lie.targetMapLinear g (CommRingCat.of ℂ) (VectorGroup.standardEpsilon ℂ)) : f = g := by
  have hd : ∀ X : Additive (lieKernel (Gak ℂ) (CommRingCat.of ℂ)),
      Lie.targetMapLinear f (CommRingCat.of ℂ) X =
        Lie.targetMapLinear g (CommRingCat.of ℂ) X := by
    exact @linear_ext_generator _ _ (_) (_) (_) (_) (LocalSplitCell.gaLieEquiv ℂ)
      (Lie.targetMapLinear f (CommRingCat.of ℂ)) (Lie.targetMapLinear g (CommRingCat.of ℂ))
      (by rwa [LocalSplitCell.gaLieEquiv_one])
  obtain ⟨H, j, hj, hc⟩ := homEqualizerSubgroup_isClosedRepresentable f g
  let : Smooth (Gak ℂ).X.hom := (gak_geometry ℂ).1
  let : ConnectedSpace (Gak ℂ).X.left := (gak_geometry ℂ).2.2
  let : IsClosedImmersion j.hom.hom.left := hc
  let : Mono j.hom.hom := hj.1
  let : Smooth H.X.hom := affineCartierSmooth ℂ H
    (by rw [← j.hom.hom.w]; infer_instance) (by rw [← j.hom.hom.w]; infer_instance)
  have htop : SubgroupFunctor.range j = ⊤ := by
    apply lieSubgroupEquality ℂ (Gak ℂ) H j hc
    intro X
    have hm : X.val ∈ (homEqualizerSubgroup f g).carrier _ :=
      (mem_homEqualizerSubgroup f g X.val).mpr
        (congrArg (fun Y : Additive (lieKernel G (CommRingCat.of ℂ)) => Y.toMul.val)
          (hd (Additive.ofMul X)))
    rw [← hj.2] at hm
    obtain ⟨y, hy⟩ := SubgroupFunctor.mem_range.mp hm
    exact ⟨⟨y, mem_lieKernel_of_comp j y (by rw [hy]; exact X.property)⟩, hy⟩
  apply hom_ext_points
  intro T x
  apply (mem_homEqualizerSubgroup f g x).mp
  rw [← hj.2, htop]
  trivial

/-- The pinned action permutes simple Chevalley root maps with their parameters
unchanged. -/
theorem dualPointAction_rootPoint (D : BasedDatum.{0,0,0})
    (a : basedAutomorphisms D.datum D.base) (j : D.I) (hj : j ∈ D.base.support) (r : ℂ) :
    dualPointAction D a (rootPoint D j r) = rootPoint D (a.val.indexEquiv j) r := by
  let b := splitOuterEquiv (dualDatum D) ℂ (flipBased D.datum D.base a)
  let i : (chev D).splitPinning.base.support := ⟨j, ((chev D).splitPinning_simple_iff j).mpr hj⟩
  have hv := (chev D).splitPinning.basedRootDatumAutLift_rootVector b i
  rw [(chev D).splitPinning_rootVector, (chev D).splitPinning_rootVector] at hv
  have he : (chev D).u j ≫ (dualPinnedAction D a).asIso.hom =
      (chev D).u (a.val.indexEquiv j) := by
    apply ga_hom_ext
    rw [Lie.targetMapLinear_comp, LinearMap.comp_apply]
    exact hv
  change (gaPoint r ≫ ((chev D).u j).hom.hom) ≫
    (dualPinnedAction D a).asIso.hom.hom.hom =
      gaPoint r ≫ ((chev D).u (a.val.indexEquiv j)).hom.hom
  rw [Category.assoc, ← he]
  rfl

end RootMaps

theorem exists_sum_of_closure {Y : Type} [AddCommGroup Y] {x : Y} {Δ : Set Y}
    (h : x ∈ AddSubmonoid.closure Δ) :
    ∃ c : Y →₀ ℕ, (c.support : Set Y) ⊆ Δ ∧ x = c.sum (fun y k => k • y) := by
  have hx : x ∈ Submodule.span ℕ (id '' Δ) := by
    rw [Set.image_id]
    exact Submodule.closure_subset_span h
  obtain ⟨c, hc, he⟩ := (Finsupp.mem_span_image_iff_linearCombination ℕ (v := id)).mp hx
  exact ⟨c, hc, he.symm⟩

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}

local notation "K" => AlgebraicClosure F
local notation "Γ" => Gal(AlgebraicClosure F/F)

omit [NumberField F] in
/-- A based action on the coroot indices, together with equivariant root maps,
gives the splitting expressed in cocharacter coordinates. -/
theorem splitting_of_based {L : MatrixLGroup Γ} (M : DualModel F G L)
    (s : Γ →* ComplexGL L.n) (hs : Continuous s) (hL : ∀ σ, (s σ, σ) ∈ L.group)
    (a : Choice F G) {I X : Type} [AddCommGroup X]
    (P : RootPairing I ℤ X (a.lattice K)) (b : P.Base)
    (hr : Set.range P.coroot = {x | IsDualRoot a L (M.embed a) x})
    (f : Γ → P.Aut) (hb : ∀ σ i, i ∈ b.support → (f σ).indexEquiv i ∈ b.support)
    (hf : ∀ σ x, (f σ).coweightEquiv x = torusAction a σ⁻¹ x)
    (ht : ∀ σ z, s σ * M.embed a z * (s σ)⁻¹ =
      M.embed a (z.comp (torusAction a σ⁻¹).toAddMonoidHom.toMultiplicative))
    (u : I → ℂ → ComplexGL L.n)
    (hu : ∀ i ∈ b.support, IsDualRootHom L a (M.embed a) (P.coroot i) (u i))
    (he : ∀ σ i, i ∈ b.support → ∀ r, s σ * u i r * (s σ)⁻¹ = u ((f σ).indexEquiv i) r) :
    IsSplittingSection M s := by
  classical
  let Δ := P.coroot '' (b.support : Set I)
  let v := Function.extend P.coroot u (fun _ _ => 1)
  have hv (i) : v (P.coroot i) = u i := P.coroot.injective.extend_apply _ _ i
  have hr' (x) : x ∈ Set.range P.coroot ↔ IsDualRoot a L (M.embed a) x :=
    Set.ext_iff.mp hr x
  refine ⟨hs, hL, a, Δ, v, b.linearIndepOn_coroot.id_image, ?_, ?_, fun σ => ⟨ht σ, ?_⟩⟩
  · intro x hx
    obtain ⟨i, rfl⟩ := (hr' x).mpr hx
    rcases b.coroot_mem_or_neg_mem i with h | h
    · obtain ⟨c, hc, heq⟩ := exists_sum_of_closure h
      exact ⟨c, hc, .inl heq⟩
    · obtain ⟨c, hc, heq⟩ := exists_sum_of_closure h
      exact ⟨c, hc, .inr heq⟩
  · rintro _ ⟨i, hi, rfl⟩
    rw [hv]
    exact ⟨(hr' _).mp ⟨i, rfl⟩, hu i hi⟩
  · rintro _ ⟨i, hi, rfl⟩
    have hback : torusAction a σ⁻¹ (P.coroot ((f σ).indexEquiv i)) = P.coroot i := by
      rw [← hf, RootPairing.Equiv.coweightEquiv_apply,
        RootPairing.Hom.coroot_coweightMap_apply, Equiv.symm_apply_apply]
    have hforw : torusAction a σ (P.coroot i) = P.coroot ((f σ).indexEquiv i) := by
      rw [← hback, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
      rfl
    rw [hforw, hv, hv]
    exact ⟨⟨_, hb σ i hi, rfl⟩, he σ i hi⟩

section Induced

variable (D : BasedDatum.{0,0,0}) {Q : Type} [Group Q] [Fintype Q] [DecidableEq Q]
  (φ : Q →* basedAutomorphisms D.datum D.base) (q : Gal(AlgebraicClosure F/F) →* Q)

set_option maxHeartbeats 1200000 in
omit [NumberField F] in
/-- The induced representation carries a splitting whenever the torus
identification respects the based action, up to a single inner conjugation. -/
theorem splitting_of_induced (M : DualModel F G (lgroup D φ q)) (a : Choice F G)
    (hq : ∃ H : Subgroup Γ, IsOpen (H : Set Γ) ∧ H ≤ q.ker)
    {I X : Type} [AddCommGroup X] (P : RootPairing I ℤ X (a.lattice K)) (b : P.Base)
    (hr : Set.range P.coroot = {x | IsDualRoot a (lgroup D φ q) (M.embed a) x})
    (f : Γ → P.Aut) (hb : ∀ σ i, i ∈ b.support → (f σ).indexEquiv i ∈ b.support)
    (hf : ∀ σ x, (f σ).coweightEquiv x = torusAction a σ⁻¹ x)
    (e : RootPairing.Equiv D.datum P)
    (he : ∀ j, j ∈ D.base.support ↔ e.indexEquiv j ∈ b.support)
    (hstar : ∀ σ, RootPairing.Equiv.comp e (φ (q σ)).val = RootPairing.Equiv.comp (f σ) e)
    (g : ComplexGL (lgroup D φ q).n) (hg : g ∈ (lgroup D φ q).dual)
    (hT : ∀ z, M.embed a z = MulAut.conj g (rep D φ (dualSection D
      (z.comp e.coweightEquiv.symm.toAddMonoidHom.toMultiplicative)))) :
    ∃ s, IsSplittingSection M s := by
  let t : Γ →* ComplexGL (lgroup D φ q).n := (blockShift D).comp q
  let c := MulAut.conj g
  let s := c.toMonoidHom.comp t
  let u (i : I) (r : ℂ) := c (rep D φ (rootPoint D (e.indexEquiv.symm i) r))
  have ht : Continuous t := by
    obtain ⟨H, hH, hker⟩ := hq
    apply continuous_of_le_ker t H hH
    intro σ hσ
    change blockShift D (q σ) = 1
    rw [MonoidHom.mem_ker.mp (hker hσ), map_one]
  have hs : Continuous s := by
    change Continuous (fun σ => g * t σ * g⁻¹)
    exact (continuous_const.mul ht).mul continuous_const
  have hsL (σ) : (s σ, σ) ∈ (lgroup D φ q).group := by
    have htL : (t σ, σ) ∈ (lgroup D φ q).group := by
      change t σ * (t σ)⁻¹ ∈ (rep D φ).range
      rw [mul_inv_cancel]
      exact Subgroup.one_mem _
    have hgm : (g, (1 : Γ)) ∈ (lgroup D φ q).group := hg
    have hc := (lgroup D φ q).group.mul_mem ((lgroup D φ q).group.mul_mem hgm htL)
      ((lgroup D φ q).group.inv_mem hgm)
    change (g * t σ * g⁻¹, 1 * σ * 1⁻¹) ∈ (lgroup D φ q).group at hc
    rw [one_mul, inv_one, mul_one] at hc
    exact hc
  refine ⟨s, splitting_of_based M s hs hsL a P b hr f hb hf ?_ u ?_ ?_⟩
  · intro σ z
    let y : Langlands.Endoscopy.DualTorus D :=
      z.comp e.coweightEquiv.symm.toAddMonoidHom.toMultiplicative
    rw [hT, hT]
    change c (blockShift D (q σ)) * c (rep D φ (dualSection D y)) *
      (c (blockShift D (q σ)))⁻¹ = c _
    rw [← map_inv c, ← map_mul c, ← map_mul c, blockShift_conj, dualPointAction_section]
    apply congrArg (fun v => c (rep D φ (dualSection D v)))
    refine MonoidHom.ext fun ν => ?_
    induction ν using Multiplicative.rec with
    | ofAdd ν =>
      rw [dualAction_apply]
      change z (ofAdd (e.coweightEquiv.symm ((φ (q σ)).val.coweightEquiv ν))) =
        z (ofAdd (torusAction a σ⁻¹ (e.coweightEquiv.symm ν)))
      refine congrArg (fun x => z (ofAdd x)) ?_
      apply e.coweightEquiv.injective
      rw [LinearEquiv.apply_symm_apply, ← hf]
      have h := congrArg (fun m => m.coweightEquiv (e.coweightEquiv.symm ν)) (hstar σ)
      simpa only [coweightEquiv_comp_apply, LinearEquiv.apply_symm_apply] using h
  · intro i _
    let j := e.indexEquiv.symm i
    have hei : e.coweightEquiv.symm (D.datum.coroot j) = P.coroot i := by
      apply e.coweightEquiv.injective
      rw [LinearEquiv.apply_symm_apply, RootPairing.Equiv.coweightEquiv_apply,
        RootPairing.Hom.coroot_coweightMap_apply]
    refine ⟨c.injective.comp ((rep_injective D φ).comp (rootPoint_injective D j)),
      fun r r' => ?_, fun r => ?_, ?_, fun z r => ?_⟩
    · simp only [u, rootPoint_add, map_mul]
    · have hm : rep D φ (rootPoint D j r) ∈ (lgroup D φ q).dual := by
        rw [lgroup_dual]
        exact ⟨_, rfl⟩
      exact (lgroup D φ q).dual.mul_mem ((lgroup D φ q).dual.mul_mem hg hm)
        ((lgroup D φ q).dual.inv_mem hg)
    · exact DualRealization.conj_entries_polynomial g _ (rep_rootPoint_polynomial D φ j)
    · let y : Langlands.Endoscopy.DualTorus D :=
        z.comp e.coweightEquiv.symm.toAddMonoidHom.toMultiplicative
      rw [hT]
      change c (rep D φ (dualSection D y)) * c (rep D φ (rootPoint D j r)) *
        (c (rep D φ (dualSection D y)))⁻¹ = c (rep D φ (rootPoint D j _))
      rw [← map_inv c, ← map_mul c, ← map_mul c, ← map_inv (rep D φ), ← map_mul (rep D φ),
        ← map_mul (rep D φ), dualSection_conj_rootPoint]
      have hy : y (ofAdd (D.datum.coroot j)) = z (ofAdd (P.coroot i)) :=
        congrArg (fun x => z (ofAdd x)) hei
      rw [hy]
  · intro σ i hi r
    let j := e.indexEquiv.symm i
    have hj : j ∈ D.base.support := (he j).mpr (by simpa only [j, Equiv.apply_symm_apply] using hi)
    have hij : (φ (q σ)).val.indexEquiv j = e.indexEquiv.symm ((f σ).indexEquiv i) := by
      apply e.indexEquiv.injective
      rw [Equiv.apply_symm_apply]
      have h := congrArg (fun m => m.indexEquiv j) (hstar σ)
      change e.indexEquiv ((φ (q σ)).val.indexEquiv j) = (f σ).indexEquiv (e.indexEquiv j) at h
      simpa only [j, Equiv.apply_symm_apply] using h
    change c (blockShift D (q σ)) * c (rep D φ (rootPoint D j r)) *
      (c (blockShift D (q σ)))⁻¹ = c (rep D φ (rootPoint D _ r))
    rw [← map_inv c, ← map_mul c, ← map_mul c, blockShift_conj,
      dualPointAction_rootPoint D _ j hj, hij]

end Induced

section Pinning

variable (hG : IsConnectedReductive G) [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  (a₀ : Choice F G) (d : GaloisPinningData F (AlgebraicClosure F) G) (hd : IsMaximalTorus d.inclusion)

set_option maxHeartbeats 800000 in
/-- Changing the comparison with the reference torus to the one respecting
the chosen pinning amounts to one dual conjugation. -/
theorem align_embedding
    (y : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶
      ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X)
    (ψ : (pin hG a₀).toSplitPinning.torus ≅ d.toSplitPinning.torus)
    (e : RootPairing.Equiv (pin hG a₀).toSplitPinning.rootDatum d.toSplitPinning.rootDatum)
    (hy : a₀.IsConjugationComparison K (DualRealization.choiceOfTorus hG d.torus d.inclusion hd)
      y ψ)
    (hψ : ⇑e.weightMap = ⇑(characterLattice.congr ψ)) :
    ∃ g ∈ (theLGroup hG a₀).dual, ∀ z,
      embed hG a₀ (DualRealization.choiceOfTorus hG d.torus d.inclusion hd) z =
        MulAut.conj g (rep (baseDatum hG a₀) (outerIncl hG a₀)
          (dualSection (baseDatum hG a₀) (z.comp e.coweightEquiv.symm.toAddMonoidHom.toMultiplicative))) := by
  let a := DualRealization.choiceOfTorus hG d.torus d.inclusion hd
  have hc := (transport_comparison hG a₀ a).symm.trans hy
  obtain ⟨x, hx, hconj⟩ := (embed_compare hG a₀ a a _).mp ⟨_, hc⟩
  have he := (weightMap_iff_coweightMap (pin hG a₀).toSplitPinning.isRootDatum.1
    d.toSplitPinning.isRootDatum.1 e ψ).mp (fun χ => congrFun hψ χ)
  have he' (ν : a₀.lattice K) : e.coweightEquiv.symm ν = ν ≫ ψ.hom := by
    apply e.coweightEquiv.injective
    rw [LinearEquiv.apply_symm_apply, he, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  refine ⟨x⁻¹, (theLGroup hG a₀).dual.inv_mem hx, fun z => ?_⟩
  have ht : dualTransport hG a₀ a
      (dualPullback a a ((transport hG a₀ a).iso.symm ≪≫ ψ).hom z) =
        z.comp e.coweightEquiv.symm.toAddMonoidHom.toMultiplicative := by
    refine MonoidHom.ext fun ν => ?_
    induction ν using Multiplicative.rec with
    | ofAdd ν =>
      rw [dualTransport_apply, transport_coweight_symm]
      change z (ofAdd ((ν ≫ (transport hG a₀ a).iso.hom) ≫
        ((transport hG a₀ a).iso.inv ≫ ψ.hom))) = z (ofAdd (e.coweightEquiv.symm ν))
      rw [he', Category.assoc, Iso.hom_inv_id_assoc]
  rw [← ht, ← embed_apply, ← hconj, MulAut.conj_apply, inv_inv]
  group
  rfl

set_option maxHeartbeats 800000 in
include hd in
theorem splitting_of_pinning
    (hb : ∀ σ, d.galoisAction σ ∈ d.toSplitPinning.basedRootDatumAut) :
    ∃ s, IsSplittingSection (dualModelOfChoice hG a₀) s := by
  obtain ⟨y, ψ, e, hy, hψ, he, hstar⟩ :=
    StarActionIndependence.starActionIndependence F K G (pin hG a₀) d
  obtain ⟨g, hg, hT⟩ := align_embedding hG a₀ d hd y ψ e hy hψ
  let a := DualRealization.choiceOfTorus hG d.torus d.inclusion hd
  have hq : ∃ H : Subgroup Γ, IsOpen (H : Set Γ) ∧ H ≤ (outerProj hG a₀).ker := by
    obtain ⟨H, hH, -, hle⟩ := exists_open_le_ker_star hG a₀
    exact ⟨H, hH, by rw [MonoidHom.ker_rangeRestrict]; exact hle⟩
  refine splitting_of_induced (baseDatum hG a₀) (outerIncl hG a₀) (outerProj hG a₀)
    (dualModelOfChoice hG a₀) a hq d.toSplitPinning.rootDatum d.toSplitPinning.base
    (DualRealization.coroots_eq hG d hd _) (fun σ => (d.starAction σ).val)
    (fun σ i => ((d.starAction σ).property i).mp) ?_ e he hstar g hg hT
  intro σ ν
  rw [d.starAction_eq_galoisAction σ (hb σ)]
  rfl

end Pinning

/-- The matrix dual of a quasi-split group can be equipped with a continuous
section preserving a splitting for a rational maximal torus. -/
theorem exists_pinned_model (hqs : IsQuasiSplit G) :
    ∃ (L : MatrixLGroup Γ) (M : DualModel F G L) (s : Γ →* ComplexGL L.n),
      IsSplittingSection M s := by
  have hG := hqs.isConnectedReductive
  have := hG.isAffineHom
  have : LocallyOfFiniteType G.X.hom := by
    have := hG.smooth
    infer_instance
  obtain ⟨d, hd, hb⟩ := DualRealization.exists_basedPinning hqs
  let a₀ := chosenChoice F G hG
  exact ⟨theLGroup hG a₀, dualModelOfChoice hG a₀, splitting_of_pinning hG a₀ d hd hb⟩

end Langlands.Endoscopy.Global.ZDual
