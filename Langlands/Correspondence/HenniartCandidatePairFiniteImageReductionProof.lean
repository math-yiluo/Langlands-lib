import Langlands.Correspondence.HenniartCandidatePairBaseChangeStatement
import Langlands.ClassFieldTheory.Local.CommonClosureExistenceProof
import Langlands.Correspondence.HenniartFiniteTwist
import Langlands.VirtualRepresentation.ScalarKernelBrauer
import Langlands.VirtualRepresentation.Weil.UnitaryExpansion
import Langlands.Weil.Local.ContinuityProof

/-! # The local finite-image reduction for compatible Henniart candidates -/

noncomputable section

namespace Langlands.Henniart

open Langlands.Correspondence Langlands.VirtualRepresentation Langlands.Weil.Local
open StableMap Numerical

universe uK uW uV

variable {p : ℕ} [Fact p.Prime]

private theorem stableImage_rankExtension (K : PadicField.{uK} p) {n : ℕ+}
    (hUTI : UnramifiedTwistIndependenceStatement.{uK, uW, uV, uW})
    (hK : StableExistsAt.{uK, uW, uV, uW} K n) (σ : IrreducibleWeilClass.{uK, uW} K n)
    {b : LocalWeil.UnitaryBasis.{uK, uW} K} (hb : b.val = ⟨n, σ⟩)
    {y : PadicSupercuspidal.UnitaryLattice.{uK, uV} K}
    (hy : IsStableImage.{uK, uW, uV, uW} K b y) :
    PadicSupercuspidal.includeUnitary K y =
      generator (⟨n, Extension.rankExtension K hK σ⟩ : PadicSupercuspidal.Basis K) := by
  obtain ⟨π, rfl, _⟩ := hy.exists_generator K
  have decomp : Extension.IsStableDecomposition.{uK, uW, uV, uW} K ⟨n, σ⟩ 1 b π := by
    refine ⟨?_, hy⟩
    rw [show localUnramifiedCharacter K 1 = 1 from map_one (unramifiedCharacterHom (localDegree K)),
      Weil.twistBasisEquiv_one]
    exact hb
  rw [Extension.PadicSupercuspidal.includeUnitary_generator, Extension.sigma_rankExtension,
    Extension.rankExtensionBasis_eq K hK hUTI decomp,
    PadicSupercuspidal.unramifiedTwistBasisEquiv_one]
  rfl

open FiniteRepresentation in
private def basisRepresentative (K : PadicField.{uK} p) (b : LocalWeil.Basis.{uK, uW} K) :
    ContinuousObjects.{uK, uW} (localWeilGroup K) :=
  ⟨(Quotient.out b.2.val).val, (Quotient.out b.2.val).property.1⟩

private theorem classOf_basisRepresentative (K : PadicField.{uK} p)
    (b : LocalWeil.Basis.{uK, uW} K) :
    FiniteRepresentation.classOf (basisRepresentative K b).val = Weil.underlyingClass _ b := by
  rw [Weil.underlyingClass, ← Quotient.out_eq b.2.val]
  rfl

private theorem realizeExact_basisRepresentative (K : PadicField.{uK} p)
    (b : LocalWeil.Basis.{uK, uW} K) :
    LocalWeil.realizeExact K (generator b) =
      ExactGrothendieckGroup.ofRepresentation _ (basisRepresentative K b) := by
  rw [LocalWeil.realizeExact_generator]
  congr 1
  unfold Weil.basisContinuousClass
  nth_rw 1 [← Quotient.out_eq b.2.val]
  rfl

open FiniteRepresentation in
private theorem hasFiniteImage_basisRepresentative (K : PadicField.{uK} p)
    {b : LocalWeil.UnitaryBasis.{uK, uW} K} {Q : Type uK} [Group Q] [Finite Q]
    {q : Field.absoluteGaloisGroup K.Carrier →* Q}
    (hb : generator b ∈ LocalWeil.unitaryFiniteFactoringSupported K q) :
    (basisRepresentative K b.val).val.HasFiniteImage := by
  obtain ⟨R, hR⟩ := Extension.factorsThrough_of_mem K hb
  let f := q.comp (localProjection K).toMonoidHom
  obtain ⟨e⟩ := (classOf_eq_iff (of (R.representation.comp f)) (basisRepresentative K b.val).val).mp
    (hR.trans (classOf_basisRepresentative K b.val).symm)
  apply Extension.hasFiniteImage_of_equiv e
  exact (Set.finite_range R.representation).subset (by rintro _ ⟨w, rfl⟩; exact ⟨f w, rfl⟩)

open FiniteRepresentation in
private theorem hasFiniteImage_directSum_summand {G : Type uK} [Group G] {d : ℕ}
    (B : Fin d → FiniteRepresentation.{0, uK, uW} ℂ G)
    (hB : (directSum B).HasFiniteImage) (i : Fin d) : (B i).HasFiniteImage := by
  let M := fun j => (B j : Type uW)
  let extract (T : Module.End ℂ (directSum B)) : Module.End ℂ (B i) :=
    (DirectSum.component ℂ _ M i).comp (T.comp (DirectSum.lof ℂ _ M i))
  apply (hB.image extract).subset
  rintro _ ⟨g, rfl⟩
  refine ⟨(directSum B).representation g, ⟨g, rfl⟩, ?_⟩
  ext v
  change ((DirectSum.lmap (fun j => (B j).representation g))
    (DirectSum.lof ℂ _ M i v)) i = (B i).representation g v
  rw [DirectSum.lmap_lof]
  exact DirectSum.lof_apply (M := M) ℂ i _

open FiniteRepresentation in
private theorem unitary_finiteFactoring_of_finiteImage (K : PadicField.{uK} p)
    (b : LocalWeil.Basis.{uK, uW} K) (hb : (basisRepresentative K b).val.HasFiniteImage) :
    ∃ b₀ : LocalWeil.UnitaryBasis.{uK, uW} K, b₀.val = b ∧ IsFiniteFactoring K b₀ := by
  let B := basisRepresentative K b
  let b₀ : LocalWeil.UnitaryBasis.{uK, uW} K :=
    ⟨b, B.val, B.val.isUnitary_of_hasFiniteImage hb, classOf_basisRepresentative K b⟩
  have hGalois := ((localWeilGaloisTypeFor K B.val).1).2 ⟨B.property, hb⟩
  obtain ⟨Q, _, _, q, ρ, hρ⟩ := LocalWeil.exists_finiteQuotient_of_isLocalGaloisType K B.val hGalois
  refine ⟨b₀, rfl, Q, inferInstance, inferInstance, q, Finsupp.single_mem_supported ℤ _ ?_⟩
  refine ⟨of ρ, ?_⟩
  change classOf (of (ρ.comp (q.comp (localProjection K).toMonoidHom))) = Weil.underlyingClass _ b
  rw [hρ]
  exact classOf_basisRepresentative K b

open FiniteRepresentation in
private def continuousDirectSum (K : PadicField.{uK} p) {d : ℕ}
    (A : Fin d → ContinuousObjects.{uK, uW} (localWeilGroup K)) :
    ContinuousObjects.{uK, uW} (localWeilGroup K) := by
  let B := fun i => (A i).val
  refine ⟨directSum B, ((localWeilContinuity K _).2.2.1).2 ?_⟩
  exact hasOpenInertiaKernel_directSum (localInertia K)
    (fun i => ((localWeilContinuity K (B i)).2.2.1).1 (A i).property)

open FiniteRepresentation ExactGrothendieckGroup in
private theorem ofRepresentation_continuousDirectSum (K : PadicField.{uK} p) {d : ℕ}
    (A : Fin d → ContinuousObjects.{uK, uW} (localWeilGroup K)) :
    ofRepresentation _ (continuousDirectSum K A) = ∑ i, ofRepresentation _ (A i) := by
  induction d with
  | zero =>
    rw [Fin.sum_univ_zero]
    exact ofRepresentation_eq_zero_of_rank_eq_zero _ _ (by
      change (directSum fun i => (A i).val).rank = 0
      rw [FiniteRepresentation.rank_directSum, Fin.sum_univ_zero])
  | succ d ih =>
    let tail := continuousDirectSum K (fun i : Fin d => A i.succ)
    let M := fun i => ((A i).val : Type uW)
    let split : (∀ i, M i) ≃ₗ[ℂ] M 0 × (∀ i : Fin d, M i.succ) :=
      { (Fin.consEquiv M).symm with
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let e := (DirectSum.linearEquivFunOnFintype ℂ _ M).trans
      (split.trans ((LinearEquiv.refl ℂ _).prodCongr
        (DirectSum.linearEquivFunOnFintype ℂ (Fin d) (fun i => M i.succ)).symm))
    have he : Representation.Equiv (continuousDirectSum K A).val.representation
        ((A 0).val.representation.prod tail.val.representation) :=
      Representation.Equiv.mk e (fun _ => LinearMap.ext fun _ =>
        Prod.ext rfl (DFinsupp.ext fun _ => rfl))
    rw [ofRepresentation_eq_add_of_equiv_prod _ (A 0) tail _ he, Fin.sum_univ_succ]
    exact congrArg (fun x => ofRepresentation _ (A 0) + x) (ih (fun i => A i.succ))

private theorem sum_generators_injective {α : Type*} :
    Function.Injective (fun s : Multiset α => (s.map generator).sum) := by
  classical
  have coefficient (s : Multiset α) (a : α) :
      (s.map generator).sum a = (s.count a : ℤ) := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons b s ih =>
      by_cases h : b = a
      · subst b
        simp [generator, ih, add_comm, Finsupp.add_apply]
      · simp [generator, Finsupp.add_apply, Ne.symm h, ih]
  intro s t h
  apply Multiset.ext.mpr
  intro a
  have hc := congrArg (fun x : IntegralLattice α => x a) h
  rw [coefficient, coefficient] at hc
  exact Nat.cast_inj.mp hc

open FiniteRepresentation ExactGrothendieckGroup in
/-- A compatible pair of candidates determines the base change of every
finite-image stable class, with the multiplicities of its Weil restriction. -/
theorem candidatePairFiniteImageReduction : CandidatePairFiniteImageReductionStatement.{uK, uW, uV} := by
  classical
  intro hPair hCE p _ S Ch hWeak hCert k hL σ hb₀ m hmdec hm
  obtain ⟨b₀, hb₀, hfin⟩ := hb₀
  obtain ⟨yL, hyL⟩ := hL b₀ (congrArg Sigma.fst hb₀) hfin
  obtain ⟨QL, _, _, qL, hqL, evalL⟩ := hyL.exists_quotient S.base
  obtain ⟨l, rfl, hdecomp⟩ := hmdec
  let φ := extensionWeilMap S.base S.top S.embedding
  let b (i : Fin l.length) : LocalWeil.Basis.{uK, uW} S.top := ⟨(l.get i).1.succPNat, (l.get i).2⟩
  let A := basisRepresentative S.base b₀.val
  let B (i : Fin l.length) := basisRepresentative S.top (b i)
  have hClasses : classOf (restrict φ.toMonoidHom A.val) =
      classOf (directSum fun i => (B i).val) := by
    rw [← restrictClass_classOf, ← directSumClass_classOf]
    simp only [A, B, classOf_basisRepresentative, hb₀]
    exact hdecomp
  obtain ⟨e⟩ := (classOf_eq_iff _ _).mp hClasses
  have hRestrFinite : (restrict φ.toMonoidHom A.val).HasFiniteImage :=
    (hasFiniteImage_basisRepresentative S.base hqL).subset (by
      rintro _ ⟨g, rfl⟩
      exact ⟨φ g, rfl⟩)
  have hSumFinite := Extension.hasFiniteImage_of_equiv e hRestrFinite
  choose bM hbM hfinM using fun i =>
    unitary_finiteFactoring_of_finiteImage S.top (b i)
      (hasFiniteImage_directSum_summand (fun j => (B j).val) hSumFinite i)
  have hRank (i : Fin l.length) : StableExistsAt.{uK, uW, uV, uW} S.top (b i).1 :=
    hm (l.get i) (List.get_mem l i)
  choose yM hyM using fun i =>
    hRank i (bM i) (congrArg Sigma.fst (hbM i)) (hfinM i)
  choose Q groupQ finiteQ q _ evalM using fun i => (hyM i).exists_quotient S.top
  let := groupQ
  let := finiteQ
  let d : Field.absoluteGaloisGroup S.top.Carrier →* ((i : Fin l.length) → Q i) := MonoidHom.pi q
  let qM := d.rangeRestrict
  let f (i : Fin l.length) : d.range →* Q i := (Pi.evalMonoidHom Q i).comp d.range.subtype
  have hf (i : Fin l.length) : (f i).comp qM = q i := MonoidHom.ext fun _ => rfl
  obtain ⟨WL, AL, ΦL, WM, AM, ΦM, hΦL, hΦM, hCompat⟩ :=
    hPair p S Ch hWeak hCert QL qL d.range qM
  obtain ⟨xL, hxL, hΦLx⟩ := evalL qL (MonoidHom.id QL) (MonoidHom.id_comp qL) WL AL ΦL hΦL
  choose xM hxM hΦMx using fun i => evalM i qM (f i) (hf i) WM AM ΦM hΦM
  obtain ⟨x', hRes, hCh⟩ := hCompat xL (hxL ▸ hqL)
  have hExactL : ExactGrothendieckGroup.continuousRestrict φ (LocalWeil.realizeExact S.base
      (LocalWeil.includeUnitary S.base xL)) = ∑ i, ofRepresentation _ (B i) := by
    rw [hxL]
    change ExactGrothendieckGroup.continuousRestrict φ (LocalWeil.realizeExact S.base
      (Weil.includeUnitary (localWeilGroup S.base) (generator b₀))) = _
    rw [Weil.includeUnitary_generator, realizeExact_basisRepresentative,
      ← ofRepresentation_continuousDirectSum]
    let R := FiniteRepresentation.continuousRestrict φ.toMonoidHom φ.continuous A
    calc
      _ = ofRepresentation _ R := restrict_ofRepresentation φ.toMonoidHom _ _ _ A
      _ = _ := by
        apply ofRepresentation_eq_of_equiv
        change FiniteRepresentation.Equiv (restrict φ.toMonoidHom A.val)
          (directSum fun i => (B i).val)
        exact e
  have hExactM (i : Fin l.length) : LocalWeil.realizeExact S.top
      (LocalWeil.includeUnitary S.top (xM i)) = ofRepresentation _ (B i) := by
    rw [hxM i]
    change LocalWeil.realizeExact S.top
      (Weil.includeUnitary (localWeilGroup S.top) (generator (bM i))) = _
    rw [Weil.includeUnitary_generator, hbM i, realizeExact_basisRepresentative]
  have hxx : x' = ∑ i, xM i := by
    apply Subtype.ext
    apply Weil.realizeExact_includeUnitary_injective (localWeilGroup S.top)
    change LocalWeil.realizeExact S.top (LocalWeil.includeUnitary S.top x') =
      LocalWeil.realizeExact S.top (LocalWeil.includeUnitary S.top (WM.subtype (∑ i, xM i)))
    rw [← hRes, hExactL, map_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => (hExactM i).symm
  have hUTI := Extension.unramifiedTwistIndependence_of_reciprocity hCE
    LocalClassField.commonClosureReciprocityExistence
  have hBase : PadicSupercuspidal.includeUnitary S.base (ΦL xL) =
      generator (⟨k.succPNat, Extension.rankExtension S.base hL σ⟩ :
        PadicSupercuspidal.Basis.{uK, uV} S.base) := by
    rw [hΦLx]
    exact stableImage_rankExtension S.base hUTI hL σ hb₀ hyL
  let t (i : Fin l.length) : Σ j : ℕ, SupercuspidalAutomorphicClass.{uK, uV} S.top j.succPNat :=
    ⟨(l.get i).1, Extension.rankExtension S.top (hRank i) (l.get i).2⟩
  let tag (ρ : Σ j : ℕ, SupercuspidalAutomorphicClass.{uK, uV} S.top j.succPNat) :
      PadicSupercuspidal.Basis.{uK, uV} S.top := ⟨ρ.1.succPNat, ρ.2⟩
  have hTop (i : Fin l.length) : PadicSupercuspidal.includeUnitary S.top (ΦM (xM i)) =
      generator (tag (t i)) := by
    rw [hΦMx i]
    exact stableImage_rankExtension S.top hUTI (hRank i) (l.get i).2 (hbM i) (hyM i)
  have hAutoSum : PadicSupercuspidal.includeUnitary S.top (ΦM x') = ∑ i, generator (tag (t i)) := by
    rw [hxx, map_sum]
    change PadicSupercuspidal.includeUnitary S.top (AM.subtype (∑ i, ΦM (xM i))) = _
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => hTop i
  rw [hBase, hAutoSum, cyclicBaseChangeLatticeMap] at hCh
  simp only [VirtualRepresentation.extend, generator, Finsupp.linearCombination_single, one_smul]
    at hCh
  change ((Ch k (Extension.rankExtension S.base hL σ)).map (generator ∘ tag)).sum =
    ∑ i, generator (tag (t i)) at hCh
  let imageOf (τ : Σ j : ℕ, IrreducibleWeilClass.{uK, uW} S.top j.succPNat)
      (h : StableExistsAt.{uK, uW, uV, uW} S.top τ.1.succPNat) :
      Σ j : ℕ, SupercuspidalAutomorphicClass.{uK, uV} S.top j.succPNat :=
    ⟨τ.1, Extension.rankExtension S.top h τ.2⟩
  have hList : (l : Multiset _).pmap imageOf hm = Multiset.ofList (List.ofFn t) := by
    change Multiset.ofList (l.pmap imageOf (fun τ h => hm τ h)) = Multiset.ofList (List.ofFn t)
    refine congrArg Multiset.ofList ?_
    apply List.ext_getElem (by simp)
    intro i hi hti
    simp [List.getElem_pmap, imageOf, t, List.get_eq_getElem]
  have hTag : Function.Injective tag := by
    rintro ⟨a, ρ⟩ ⟨b, θ⟩ h
    obtain ⟨hab, hρθ⟩ := Sigma.mk.inj_iff.mp h
    have : a = b := Nat.succPNat_injective hab
    subst b
    cases hρθ
    rfl
  rw [hList]
  apply Multiset.map_injective hTag
  apply sum_generators_injective
  simp only [Multiset.map_map, Multiset.map_coe, Multiset.sum_coe, List.map_ofFn,
    List.sum_ofFn, Function.comp_apply]
  exact hCh

end Langlands.Henniart
