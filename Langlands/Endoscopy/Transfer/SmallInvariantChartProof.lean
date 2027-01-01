import Langlands.Endoscopy.Transfer.SmallInvariantChart
import Langlands.Endoscopy.LieTrace.Sl2DilationProof
import Langlands.Endoscopy.LieTrace.NullTripleProof
import Langlands.Endoscopy.LieKernel.CartanExponentialProof
import Langlands.TraceFormula.Local.RaoLogarithmProof
import Langlands.TraceFormula.Local.RaoLieStructureProof
import Langlands.HarmonicAnalysis.UnitConjugation.OrderLevels
import Langlands.HarmonicAnalysis.RowTensorDecompositionProof
import Langlands.AlgebraicGeometry.PointTopology.RationalPointEvaluation

/-! # Shrinking exponential coordinates by continuous adjoint invariants -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology Filter Set
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Transfer.Exponential
open GroupScheme Weighted Weighted.RationalLie TraceFormula.Local HarmonicAnalysis LieTrace
open scoped SimultaneousTransfer.PointInstances GroupScheme.Lie.FieldLie Weighted.RationalLie
  LieKernel.Instances
universe u

namespace Shrinking

set_option maxHeartbeats 950000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {J : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom J.X.hom] [LocallyOfFiniteType J.X.hom]

private theorem contracting (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] :
    ∃ a : F, a ≠ 0 ∧ Tendsto (fun n : ℕ => a ^ n) atTop (𝓝 0) := by
  obtain ⟨a, ha, h⟩ := Valuation.IsNontrivial.exists_lt_one (v := ValuativeRel.valuation F)
  exact ⟨a, by simpa using ha, UnitConjugation.tendsto_pow_atTop_nhds_zero_of_valuation_lt_one h⟩

omit [LocallyOfFiniteType J.X.hom] in
/-- The zero vector and the raising vectors of rational triples contract in their orbits. -/
private theorem contract [CharZero F] {x : Space J}
    (hx : x = 0 ∨ ∃ H Y, IsSl2Triple H x Y) :
    ∃ g : ℕ → rationalPoints J, Tendsto (fun n => g n • x) atTop (𝓝 0) := by
  rcases hx with rfl | ⟨H, Y, ht⟩
  · exact ⟨fun _ => 1, by simpa only [one_smul] using
      (tendsto_const_nhds (x := (0 : Space J)) (f := atTop (α := ℕ)))⟩
  obtain ⟨a, ha, htend⟩ := contracting F
  have hs (n : ℕ) : ∃ g : rationalPoints J, g • x = (a ^ n) ^ 2 • x := by
    obtain ⟨g, hg⟩ := sl2Dilation J ht (Units.mk0 (a ^ n) (pow_ne_zero _ ha))
    exact ⟨g, by simpa using hg x 2 (by simpa using ht.lie_h_e_smul F)⟩
  choose g hg using hs
  have : IsModuleTopology F (Space J) := ⟨rfl⟩
  have := IsModuleTopology.toContinuousSMul F (Space J)
  refine ⟨g, ?_⟩
  simp_rw [hg]
  simpa only [zero_pow (by decide : 2 ≠ 0), zero_smul] using (htend.pow 2).smul_const x

/-- A compact set separated from the null directions misses an invariant clopen
neighborhood of zero. Intersecting over the compact set of powers of `a` and their
limit makes the resulting neighborhood stable under contraction by `a`. -/
private theorem avoid {a : F} (ha : Tendsto (fun n : ℕ => a ^ n) atTop (𝓝 0))
    {K : Set (Space J)} (hc : IsCompact K) (hn : ∀ x ∈ K, ¬ NullDirection J x) :
    ∃ D : Set (Space J), IsClopen D ∧ 0 ∈ D ∧
      (∀ g : rationalPoints J, ∀ x ∈ D, g • x ∈ D) ∧
      (∀ x ∈ D, a • x ∈ D) ∧ K ⊆ Dᶜ := by
  have : IsModuleTopology F (Space J) := ⟨rfl⟩
  have := IsModuleTopology.toContinuousSMul F (Space J)
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  have : TotallyDisconnectedSpace F := LocalField.nonarchimedeanLocalFieldTotallyDisconnected F
  refine hc.induction_on (p := fun S => ∃ D : Set (Space J), IsClopen D ∧ 0 ∈ D ∧
    (∀ g : rationalPoints J, ∀ x ∈ D, g • x ∈ D) ∧ (∀ x ∈ D, a • x ∈ D) ∧ S ⊆ Dᶜ)
    ⟨univ, isClopen_univ, trivial, fun _ _ _ => trivial, fun _ _ => trivial, empty_subset _⟩
    (fun _ _ h ⟨D, hd, h0, hi, hs, he⟩ => ⟨D, hd, h0, hi, hs, h.trans he⟩) ?_ ?_
  · rintro _ _ ⟨D, hd, h0, hi, hs, he⟩ ⟨E, hd', h0', hi', hs', he'⟩
    refine ⟨D ∩ E, hd.inter hd', ⟨h0,h0'⟩,
      fun g x h => ⟨hi g x h.1, hi' g x h.2⟩, fun x h => ⟨hs x h.1, hs' x h.2⟩, ?_⟩
    rintro x (h | h) hx
    · exact he h hx.1
    · exact he' h hx.2
  intro x hx
  have h := hn x hx
  unfold NullDirection at h
  push Not at h
  obtain ⟨p,hp,hi,hx⟩ := h
  obtain ⟨B, -, hb, h0, hsep⟩ := exists_compact_clopen
    (isClosed_singleton.isOpen_compl.mem_nhds (show p 0 ∈ ({p x} : Set F)ᶜ from Ne.symm hx))
  let A := insert (0 : F) (range fun n : ℕ => a ^ n)
  let D : Set (Space J) := {y | ∀ c ∈ A, p (c • y) ∈ B}
  have hd : IsClopen D := by
    constructor
    · have he : D = ⋂ c ∈ A, (fun y : Space J => p (c • y)) ⁻¹' B := by
        ext y
        simp only [D, mem_ofPred_eq, mem_iInter, mem_preimage]
      rw [he]
      exact isClosed_iInter fun c => isClosed_iInter fun _ =>
        hb.isClosed.preimage (hp.comp (continuous_const_smul c))
    · apply isOpen_iff_forall_mem_open.mpr
      intro y hy
      have hcont : Continuous (fun z : F × Space J => p (z.1 • z.2)) :=
        hp.comp (continuous_fst.smul continuous_snd)
      obtain ⟨U,V,_,ho,hu,hv,hh⟩ := generalized_tube_lemma ha.isCompact_insert_range
        (isCompact_singleton (x := y)) (hb.isOpen.preimage hcont) (by
          rintro ⟨c,z⟩ ⟨hc,hz⟩
          change z = y at hz
          subst z
          exact hy c hc)
      refine ⟨V, ?_, ho, hv rfl⟩
      intro z hz c hc
      exact hh (a := (c,z)) ⟨hu hc,hz⟩
  have he : x ∉ D := by
    intro hxD
    have h1 := hxD (a ^ 0) (Or.inr ⟨0,rfl⟩)
    rw [pow_zero, one_smul] at h1
    exact hsep h1 rfl
  refine ⟨Dᶜ, mem_nhdsWithin_of_mem_nhds (hd.isClosed.isOpen_compl.mem_nhds he), D, hd,
    fun c _ => by simpa only [smul_zero] using h0, ?_, ?_, Subset.rfl⟩
  · intro g y hy c hc
    have eq : g • (c • y) = c • (g • y) := map_smul (conjugation J g) c y
    rw [← eq, hi]
    exact hy c hc
  · intro y hy c hc
    rw [smul_smul]
    apply hy
    rcases hc with rfl | ⟨n,rfl⟩
    · exact Or.inl (zero_mul _)
    · exact Or.inr ⟨n+1,pow_succ _ _⟩

/-- Saturate a compact open neighborhood `B`. The obstruction to undoing one
contraction inside the saturation is represented in a compact subset of `B`. -/
private theorem shrink [CharZero F] (hJ : IsConnectedReductive J)
    {N : Set (Space J)} (hN : N ∈ 𝓝 0) :
    ∃ D : Set (Space J), IsClopen D ∧ 0 ∈ D ∧
      (∀ g : rationalPoints J, ∀ x ∈ D, g • x ∈ D) ∧
      ∀ x ∈ D, ∃ g : rationalPoints J, g • x ∈ N := by
  have : IsModuleTopology F (Space J) := ⟨rfl⟩
  have := IsModuleTopology.toContinuousSMul F (Space J)
  have : TotallyDisconnectedSpace F := LocalField.nonarchimedeanLocalFieldTotallyDisconnected F
  have : TotallyDisconnectedSpace (Space J) :=
    (finiteDimensionalCoordinates F (Space J)).toHomeomorph.isEmbedding.isTotallyDisconnected_range.mp
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  obtain ⟨ht, -, hl⟩ := LieKernel.CartanExponentialProof.lie_top (G := J)
  obtain ⟨B, hc, ho, h0, hb⟩ := exists_compact_clopen hN
  let S : Set (Space J) := {x | ∃ g : rationalPoints J, g • x ∈ B}
  have hs : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨g,hg⟩
    have hcont : Continuous (fun y : Space J => g • y) :=
      IsModuleTopology.continuous_of_linearMap (conjugation J g).toLinearMap
    exact mem_of_superset (hcont.continuousAt (ho.isOpen.mem_nhds hg)) fun y hy => ⟨g,hy⟩
  obtain ⟨a,ha,htend⟩ := contracting F
  let K := B \ (fun y : Space J => a⁻¹ • y) ⁻¹' S
  have hk : IsCompact K := hc.diff (hs.preimage (continuous_const_smul _))
  have hn : ∀ x ∈ K, ¬ NullDirection J x := by
    intro x hx h
    obtain ⟨g, hg⟩ := contract (x := x) (or_iff_not_imp_left.mpr fun hne => nullTriple J hJ x hne h)
    have hh : Tendsto (fun n => a⁻¹ • (g n • x)) atTop (𝓝 0) := by
      simpa only [smul_zero] using hg.const_smul a⁻¹
    obtain ⟨n,hn⟩ := (hh.eventually (ho.isOpen.mem_nhds h0)).exists
    apply hx.2
    refine ⟨g n, ?_⟩
    change conjugation J (g n) (a⁻¹ • x) ∈ B
    rw [map_smul]
    exact hn
  obtain ⟨D,hd,hz,hi,hdil,hsep⟩ := avoid htend hk hn
  have step (x : Space J) (hx : x ∈ D) (hsx : a • x ∈ S) : x ∈ S := by
    obtain ⟨g, hg⟩ := hsx
    by_contra h
    apply hsep (show g • (a • x) ∈ K from ⟨hg, ?_⟩) (hi g _ (hdil x hx))
    change a⁻¹ • conjugation J g (a • x) ∉ S
    rw [map_smul, inv_smul_smul₀ ha]
    rintro ⟨k,hk⟩
    exact h ⟨k * g, by rw [mul_smul]; exact hk⟩
  refine ⟨D,hd,hz,hi,?_⟩
  intro x hx
  have hpow : Tendsto (fun n : ℕ => a ^ n • x) atTop (𝓝 0) := by
    simpa only [zero_smul] using htend.smul_const x
  obtain ⟨n,hn⟩ := (hpow.eventually (ho.isOpen.mem_nhds h0)).exists
  clear hpow
  change a ^ n • x ∈ B at hn
  have hsx : x ∈ S := by
    induction n generalizing x with
    | zero => exact ⟨1, by simpa only [pow_zero, one_smul] using hn⟩
    | succ n ih =>
      apply step x hx
      apply ih _ (hdil x hx)
      rwa [smul_smul, ← pow_succ]
  obtain ⟨g,hg⟩ := hsx
  exact ⟨g,hb hg⟩

variable [IsAffine J.X.left]

/-- Restrict a given chart to an invariant clopen over which the exponentials
are conjugate into `W`. -/
private theorem restrict_chart [CharZero F] (hJ : IsConnectedReductive J)
    (L : Chart (Iso.refl J)) {W : Set (rationalPoints J)} (hw : W ∈ 𝓝 1) :
    ∃ M : Chart (Iso.refl J), ∀ z ∈ M.V, ∃ g : rationalPoints J, g⁻¹ * z * g ∈ W := by
  let N : Set (Space J) := Subtype.val '' {x : L.U | (L.exp x).val ∈ W}
  have hn : N ∈ 𝓝 0 := by
    have he : Continuous (fun x : L.U => (L.exp x).val) :=
      continuous_subtype_val.comp L.exp.continuous
    have hh : W ∈ 𝓝 (L.exp ⟨0,L.zero⟩).val := by rwa [L.origin]
    exact L.source.isOpen.isOpenMap_subtype_val.image_mem_nhds (x := ⟨0,L.zero⟩)
      ((he.tendsto ⟨0,L.zero⟩) hh)
  obtain ⟨D,hd,hz,hi,hsmall⟩ := shrink hJ hn
  have hsub : D ⊆ L.U := by
    intro x hx
    obtain ⟨g,y,_,hy⟩ := hsmall x hx
    have h := L.inv g y
    rwa [hy, inv_smul_smul] at h
  let f : D → rationalPoints J := fun x => (L.exp (inclusion hsub x)).val
  have hf : IsOpenEmbedding f := L.target.isOpen.isOpenEmbedding_subtypeVal.comp
    (L.exp.isOpenEmbedding.comp (.inclusion hsub (hd.isOpen.preimage continuous_subtype_val)))
  have hc : IsClosedEmbedding f := L.target.isClosed.isClosedEmbedding_subtypeVal.comp
    (L.exp.isClosedEmbedding.comp (.inclusion hsub (hd.isClosed.preimage continuous_subtype_val)))
  let M : Chart (Iso.refl J) :=
    { ordinary := rfl
      U := D
      V := range f
      source := hd
      target := ⟨hc.isClosed_range, hf.isOpen_range⟩
      zero := hz
      exp := hf.isEmbedding.toHomeomorph
      graph := fun x => L.graph (inclusion hsub x)
      origin := L.origin
      inv := fun g x => hi g⁻¹ x.val x.property
      conj := fun g x => L.conj g (inclusion hsub x) }
  refine ⟨M, ?_⟩
  rintro _ ⟨x,rfl⟩
  obtain ⟨g,y,hy,he⟩ := hsmall x.val x.property
  have h := L.conj g⁻¹ (inclusion hsub x)
  change (g⁻¹)⁻¹ * f x * rationalPoints.map (𝟙 J) g⁻¹ = _ at h
  rw [rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id] at h
  refine ⟨g⁻¹, ?_⟩
  rw [h]
  have eq : (⟨(g⁻¹)⁻¹ • (inclusion hsub x).val, L.inv g⁻¹ (inclusion hsub x)⟩ : L.U) = y := by
    apply Subtype.ext
    change (g⁻¹)⁻¹ • x.val = y.val
    rw [inv_inv]
    exact he.symm
  rw [eq]
  exact hy

omit [LocallyOfFiniteType J.X.hom] in
private theorem log_in_chart [CharZero F]
    (L : Chart (Iso.refl J)) {x : Space J} (hx : x = 0 ∨ ∃ H Y, IsSl2Triple H x Y) :
    x ∈ L.U ∧ NullDirection J x := by
  obtain ⟨g,hg⟩ := contract hx
  obtain ⟨n,hn⟩ := (hg.eventually (L.source.isOpen.mem_nhds L.zero)).exists
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  refine ⟨?_, ?_⟩
  · simpa only [inv_smul_smul] using L.inv (g n) ⟨_,hn⟩
  · intro p hp hi
    have h := (hp.tendsto 0).comp hg
    simp only [Function.comp_def, hi] at h
    exact tendsto_nhds_unique tendsto_const_nhds h

end Shrinking

/-- A small chart still contains all unipotents, with null derived logarithms. -/
theorem smallInvariantChart : SmallInvariantChartStatement.{u} := by
  intro F _ _ _ _ _ J G _ _ _ _ _ j hj hJ hL W hw
  obtain ⟨L, hsmall⟩ := Shrinking.restrict_chart hJ hL.some hw
  refine ⟨L, hsmall, ?_⟩
  intro z hz
  obtain ⟨x, he, hn⟩ := raoLogarithm j hj z hz
  obtain ⟨hx, hnull⟩ := Shrinking.log_in_chart L ((raoLieStructure hJ).2 x hn)
  exact ⟨⟨x,hx⟩, LieKernel.CartanExponentialProof.lieExponential_unique (L.graph ⟨x,hx⟩) he,
    hnull.derived hJ, hnull⟩

end Langlands.Endoscopy.Transfer.Exponential
