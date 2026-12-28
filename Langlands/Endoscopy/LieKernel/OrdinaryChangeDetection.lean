import Langlands.Endoscopy.LieKernel.OrdinaryRoots
import Langlands.Endoscopy.TransferFactor.ADataChangeRoots
import Langlands.Endoscopy.TransferFactor.SplittingChangeReduction
import Langlands.Endoscopy.TransferFactor.ConjugatingIsoRootsProof
import Langlands.GroupScheme.Reductive.RootDatumGaloisCoroots
import Langlands.GroupScheme.Reductive.RootDatumExistence

/-! # Recovering the endoscopic roots from the dual point in an ordinary diagram -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Multiplicative
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.LieTrace.OrdinaryContext

open AlgebraicFundamentalGroup TransferFactor Data Parameter LocalDuality

set_option backward.isDefEq.respectTransparency false

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G S H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
  {C : OrdinaryContext K G S H}

local notation "BC" => GroupScheme.baseChange (algebraBaseMap F K)
local notation "CBC" => CommGroupScheme.baseChange (algebraBaseMap F K)

private local instance (M : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom M.X.hom] :
    IsAffineHom ((BC).obj M).X.hom := by
  change IsAffineHom (Limits.pullback.snd M.X.hom (algebraBaseMap F K))
  infer_instance

private local instance (M : GroupScheme (Spec (CommRingCat.of F))) [LocallyOfFiniteType M.X.hom] :
    LocallyOfFiniteType ((BC).obj M).X.hom := by
  change LocallyOfFiniteType (Limits.pullback.snd M.X.hom (algebraBaseMap F K))
  infer_instance

section Galois
variable [IsSepClosure F K] {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ S}


set_option maxHeartbeats 800000 in
theorem galois_pairing_of_maximal (hS : IsConnectedReductive S) (hi : IsMaximalTorus i)
    {I : Type u} {P : RootDatum I (characterLattice ((CBC).obj T)) (cocharacterLattice ((CBC).obj T))}
    (hP : IsRootDatumOf (T := (CBC).obj T) ((BC).map i) P) :
    IsGaloisRootPairing (characterLattice.galoisRepresentation F K T) (torusAction F K T) P := by
  have : Smooth S.X.hom := hS.smooth
  have hmax := (maximalTorusBaseChange F K S T i hi.1 hi.2.1).mp hi
  have : IsClosedImmersion ((BC).map i).hom.hom.left := hmax.2.1
  have : Mono ((BC).map i).hom.hom.left := hmax.2.1.mono
  have : Finite (weylImage (T := (CBC).obj T) ((BC).map i)) :=
    splitTorusWeylImageFinite K _ _ (isSplitTorus_baseChange_of_isSepClosure (E := K) T hi.1) _ hmax.2.1
  constructor
  · intro σ x y
    rw [hP.1]
    exact latticePairing_galoisRepresentation F K T σ x y
  · intro σ j
    exact ⟨IsRootDatumOf.galoisRootIndexEquiv F K i hP σ j,
      (IsRootDatumOf.galoisRootIndexEquiv_root F K i hP σ j).symm,
      (IsRootDatumOf.galoisRootIndexEquiv_coroot F K i hP σ j).symm⟩

set_option maxHeartbeats 800000 in
theorem mem_roots_iff_transported (hS : IsConnectedReductive S) (hi : IsMaximalTorus i)
    {d : GaloisPinningData F K S} {h : affinePoints S (CommAlgCat.of F K)}
    {e : d.toSplitPinning.torus ≅ (CBC).obj T}
    (he : IsConjugatingIso d i h e) (α : splitCharacters F K T) :
    α ∈ rootFinset K i ↔ ∃ j, transportedRoot d e j = α := by
  have : Smooth S.X.hom := hS.smooth
  have hmax := (maximalTorusBaseChange F K S T i hi.1 hi.2.1).mp hi
  have ht := isSplitTorus_baseChange_of_isSepClosure (E := K) T hi.1
  obtain ⟨J, _, Q, hQ, _⟩ := rootDatumExistence K _ (hS.baseChange_fieldPoint (algebraBaseMap F K))
    _ ht _ hmax
  obtain ⟨w, hw⟩ := conjugatingIsoRoots F K S hS d T i hi h e he J Q hQ
  rw [mem_rootFinset (roots_baseChange_finite hS i ht), ← show Set.range Q.root = rootSet K i from hQ.2.1]
  constructor
  · rintro ⟨k, rfl⟩
    obtain ⟨j, rfl⟩ := w.surjective k
    exact ⟨j, (hw j).1⟩
  · rintro ⟨j, rfl⟩
    exact ⟨w j, (hw j).1.symm⟩

end Galois

private theorem detect_coroot {W : Type*} [Group W] [TopologicalSpace W]
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} (D : EndoscopicDatum L a)
    {I J X Y U V : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup U] [AddCommGroup V]
    {P : RootPairing I ℤ X Y} {Q : RootPairing J ℤ U V} {b : P.Base} {bH : Q.Base}
    {j : (Multiplicative Y →* ℂˣ) →* ComplexGL L.n}
    {k : (Multiplicative V →* ℂˣ) →* ComplexGL L.n}
    {x : I → Multiplicative ℂ →* ComplexGL L.n} {xH : J → Multiplicative ℂ →* ComplexGL L.n}
    {s₀ sH : W → ComplexGL L.n}
    (hG : IsDualSplitting L.group P b j x s₀) (hH : IsDualSplitting D.group Q bH k xH sH)
    (ℓ : V ≃+ Y) (hc : ∀ t : Multiplicative Y →* ℂˣ, k (t.comp ℓ.toAddMonoidHom.toMultiplicative) = j t)
    (s : Multiplicative Y →* ℂˣ) (hs : k (s.comp ℓ.toAddMonoidHom.toMultiplicative) = D.s)
    (i : I) : s (ofAdd (P.coroot i)) = 1 ↔ ∃ l, ℓ (Q.coroot l) = P.coroot i := by
  let y := ℓ.symm (P.coroot i)
  have hy : y ≠ 0 := by simpa [y] using P.ne_zero' i
  constructor
  · intro hi
    obtain ⟨u, hu1, hu⟩ := (hG.roots_eq _ (P.ne_zero' i)).mpr ⟨i, rfl⟩
    have hmem (c) : (u c, (1 : W)) ∈ D.group := by
      let t := tensorPoint P.toLinearMap (Units.mk0 (2 : ℂ) (by norm_num)) (P.root i)
      have ht : (t (ofAdd (P.coroot i)) : ℂ) = 4 := by
        change ((Units.mk0 (2 : ℂ) (by norm_num) ^ (P.toLinearMap (P.root i) (P.coroot i)) : ℂˣ) : ℂ) = 4
        rw [P.root_coroot_two]
        norm_num
      let d := ofAdd (toAdd c / 3)
      have hcomm : Commute D.s (u d) := by
        have h := hu.2 s d
        rw [← hc, hs, hi, Units.val_one, one_mul, ofAdd_toAdd] at h
        exact mul_inv_eq_iff_eq_mul.mp h
      have htH : j t ∈ D.dual := by rw [← hc]; exact hH.torus_mem _
      have h := D.dual.mul_mem htH
        (conj_mem_dual_of_commute D (hu.1 d) hcomm (D.dual.inv_mem htH))
      rw [← mul_assoc, ← mul_assoc, hu.2, ht, ← map_inv, ← map_mul] at h
      have he : ofAdd (4 * toAdd d) * d⁻¹ = c := by
        apply toAdd.injective
        simp only [d, toAdd_mul, toAdd_inv, toAdd_ofAdd]
        ring
      rw [he] at h
      exact h
    have hroot : IsDualRootHom D.group k y u := by
      refine ⟨hmem, fun t c => ?_⟩
      let t' := t.comp ℓ.symm.toAddMonoidHom.toMultiplicative
      have h : j t' = k t := by
        rw [← hc]
        congr 1
        refine MonoidHom.ext fun a => ?_
        change t (ofAdd (ℓ.symm (ℓ (toAdd a)))) = t a
        simp
      rw [← h, hu.2]
      rfl
    obtain ⟨k, hk⟩ := (hH.roots_eq y hy).mp ⟨u, hu1, hroot⟩
    exact ⟨k, by rw [hk]; exact ℓ.apply_symm_apply _⟩
  · rintro ⟨k, hk⟩
    rw [← hk]
    obtain ⟨u, hu1, hu⟩ := (hH.roots_eq _ (Q.ne_zero' k)).mpr ⟨k, rfl⟩
    exact apply_eq_one_of_isDualRootHom D _ hs hu hu1

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
/-- The dual datum detects precisely the coroots from the pinned torus of `H`. -/
theorem pinned_detect (s : PinnedDualTorus C.pinS)
    (hs : C.jH (s.comp C.ell.toAddMonoidHom.toMultiplicative) = C.datum.s)
    (i : C.pinS.rootIndex) :
    s (ofAdd (C.pinS.toSplitPinning.rootDatum.coroot i)) = 1 ↔
      ∃ j, C.ell (C.pinH.toSplitPinning.rootDatum.coroot j) = C.pinS.toSplitPinning.rootDatum.coroot i := by
  obtain ⟨j, x, s₀, hG, hc⟩ := C.dualS
  obtain ⟨xH, sH, hH⟩ := C.dualH
  exact detect_coroot C.datum hG.2.1 hH.2.1 C.ell hc.torus s hs i

open Weighted Weighted.RationalLie
open scoped GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsSepClosure F K]
  {y : Space H} {x : Space G} {d : C.Diagram y x}

omit [LocallyOfFiniteType G.X.hom] in
/-- The transport in a factor choice also holds with the conjugation
supplied by the admissible embedding. -/
theorem FactorChoice.at_conjugatingIso (c : FactorChoice d)
    {hH : affinePoints H (CommAlgCat.of F K)}
    {eH : C.pinH.toSplitPinning.torus ≅ (CBC).obj d.target.Y.T}
    (heH : IsConjugatingIso C.pinH d.target.Y.i hH eH) :
    C.jH (c.sT.comp (cocharacterTransport C.pinH eH d.target.a.hom).toMultiplicative) = C.datum.s := by
  obtain ⟨hH₀, eH₀, hconj, hs⟩ := c.transport
  obtain ⟨_, _, hL⟩ := C.dualH
  have hker := apply_corootSpan_eq_one C.datum (MonoidHom.id _) hL.1 hs
  refine Eq.trans (congrArg C.jH ?_) hs
  refine MonoidHom.ext fun ξ => ?_
  change c.sT (ofAdd (cocharacterTransport C.pinH eH d.target.a.hom (toAdd ξ))) =
    c.sT (ofAdd (cocharacterTransport C.pinH eH₀ d.target.a.hom (toAdd ξ)))
  generalize toAdd ξ = ν
  rw [← cocharacterTransport_trans C.pinH eH₀ eH d.target.a.hom]
  have hm := sub_mem_corootSpan_of_isConjugatingIso C.pinH hconj heH ν
  have h1 : c.sT (ofAdd (cocharacterTransport C.pinH eH₀ d.target.a.hom
    (ν ≫ (eH ≪≫ eH₀.symm).hom - ν))) = 1 := hker _ hm
  rw [← sub_add_cancel (ν ≫ (eH ≪≫ eH₀.symm).hom) ν, map_add, ofAdd_add, map_mul, h1, one_mul]

section Roots

variable {z : Space S} (D : C.ImageAt y z)
  (e : C.pinS.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj D.Z.T)
  (eH : C.pinH.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj D.Y.T)
  (hy : ∀ ν : cocharacterLattice C.pinH.toSplitPinning.torus,
    ν ≫ eH.hom ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map D.a.hom = C.ell.toAddMonoidHom ν ≫ e.hom)

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [IsSepClosure F K] in
include hy in
theorem ImageAt.root_pullback (k : C.pinH.rootIndex) (i : C.pinS.rootIndex)
    (hr : ∀ ν, C.pinH.toSplitPinning.rootDatum.toLinearMap (C.pinH.toSplitPinning.rootDatum.root k) ν =
      C.pinS.toSplitPinning.rootDatum.toLinearMap (C.pinS.toSplitPinning.rootDatum.root i) (C.ell ν)) :
    characterLattice.precompose ((CBC).map D.a.hom) (transportedRoot C.pinS e i) =
      transportedRoot C.pinH eH k := by
  apply (cancel_epi eH.hom).mp
  change eH.hom ≫ (CBC).map D.a.hom ≫ e.inv ≫ C.pinS.toSplitPinning.rootDatum.root i =
    eH.hom ≫ eH.inv ≫ C.pinH.toSplitPinning.rootDatum.root k
  rw [eH.hom_inv_id_assoc]
  symm
  apply (LinearMap.IsPerfPair.bijective_left C.pinH.toSplitPinning.rootDatum.toLinearMap).injective
  refine LinearMap.ext fun ν => ?_
  rw [hr, C.pinH.toSplitPinning.isRootDatum.1, C.pinS.toSplitPinning.isRootDatum.1,
    latticePairing_apply, latticePairing_apply, ← Category.assoc eH.hom, ← Category.assoc ν, hy ν,
    Category.assoc, e.hom_inv_id_assoc]
  rfl

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include hy in
set_option maxHeartbeats 600000 in
theorem ImageAt.pullback_mem_iff (hH : IsConnectedReductive H) (hroot : C.CarriesRoots)
    {h : affinePoints H (CommAlgCat.of F K)} (heH : IsConjugatingIso C.pinH D.Y.i h eH)
    (i : C.pinS.rootIndex) :
    characterLattice.precompose ((CBC).map D.a.hom) (transportedRoot C.pinS e i) ∈
        rootFinset K D.Y.i ↔
      ∃ k, C.ell (C.pinH.toSplitPinning.rootDatum.coroot k) = C.pinS.toSplitPinning.rootDatum.coroot i := by
  rw [mem_roots_iff_transported hH D.Y.maximal heH]
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨j, hj, hr⟩ := hroot k
    have hj' := (D.root_pullback e eH hy k j hr).trans hk
    change (CBC).map D.a.hom ≫ e.inv ≫ C.pinS.toSplitPinning.rootDatum.root j =
      (CBC).map D.a.hom ≫ e.inv ≫ C.pinS.toSplitPinning.rootDatum.root i at hj'
    have heq := (cancel_epi e.inv).mp ((cancel_epi ((CBC).map D.a.hom)).mp hj')
    exact ⟨k, hj.trans (congrArg _ (C.pinS.toSplitPinning.rootDatum.root.injective heq))⟩
  · rintro ⟨k, hk⟩
    obtain ⟨j, hj, hr⟩ := hroot k
    obtain rfl := C.pinS.toSplitPinning.rootDatum.coroot.injective (hj.symm.trans hk)
    exact ⟨k, (D.root_pullback e eH hy k j hr).symm⟩

end Roots

set_option maxHeartbeats 900000 in
/-- Restriction to the actual maximal torus detects the roots of `H` there. -/
theorem FactorChoice.detect (c : FactorChoice d)
    (hS : IsConnectedReductive S) (hH : IsConnectedReductive H) (hroot : C.CarriesRoots)
    {I : Type u} [Finite I]
    {P : RootDatum I (characterLattice ((CBC).obj d.target.Z.T))
      (cocharacterLattice ((CBC).obj d.target.Z.T))}
    (hP : IsRootDatumOf (T := (CBC).obj d.target.Z.T) ((BC).map d.target.Z.i) P)
    (i : I) : c.sT (ofAdd (P.coroot i)) = 1 ↔
      P.root i ∈ rootFinsetFrom K d.target.Z.i d.target.Y.i d.target.a.hom := by
  classical
  obtain ⟨h, e, hH₀, eH, he, heH, hy⟩ := d.target.admissible
  obtain ⟨w, hw⟩ := conjugatingIsoRoots F K S hS C.pinS _ d.target.Z.i d.target.Z.maximal
    h e he I P hP
  obtain ⟨j, rfl⟩ := w.surjective i
  let t : cocharacterLattice C.pinS.toSplitPinning.torus →+ d.choice.lattice K :=
    Preadditive.rightComp _ e.hom
  let s : PinnedDualTorus C.pinS := c.sT.comp t.toMultiplicative
  have hs : C.jH (s.comp C.ell.toAddMonoidHom.toMultiplicative) = C.datum.s := by
    refine Eq.trans (congrArg C.jH ?_) (c.at_conjugatingIso heH)
    refine MonoidHom.ext fun ν => ?_
    exact congrArg (fun y => c.sT (ofAdd y)) (hy (toAdd ν)).symm
  have hm := (mem_roots_iff_transported hS d.target.Z.maximal he _).mpr ⟨j, rfl⟩
  have hf := roots_baseChange_finite hH d.target.Y.i
    (isSplitTorus_baseChange_of_isSepClosure (E := K) _ d.target.Y.maximal.1)
  rw [← (hw j).2, ← (hw j).1, rootFinsetFrom, Finset.mem_filter, and_iff_right hm,
    ← mem_rootFinset hf, d.target.pullback_mem_iff e eH hy hH hroot heH j]
  exact pinned_detect (C := C) s hs j

end Langlands.Endoscopy.LieTrace.OrdinaryContext
