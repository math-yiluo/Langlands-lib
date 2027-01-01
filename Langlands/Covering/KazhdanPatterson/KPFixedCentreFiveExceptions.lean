import Langlands.Covering.KazhdanPatterson.KPFixedCentrePositiveCancellation
import Langlands.Covering.KazhdanPatterson.KPFixedCentreSignCover

/-! # Five exceptional subspaces outside two lists of elliptic types -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 13000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 600000
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory HarmonicAnalysis Hecke
open Classification (HasScalarCharacter)
open scoped Classical
attribute [local instance] trivialCoefficientAction
namespace KPTraceCoverData
open KTheory Global NumberField IsDedekindDomain GlobalClassFieldTheory.Reciprocity Automorphic
open NormalizedTwoCocycle.Extension (projection)
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
  LocalFieldTopology.generalLinear_t2Space LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
private local instance (v : Global.FinitePlace K) : Fintype (rootsOfUnity n (HeightOneSpectrum.adicAbv K v).Completion) :=
  Fintype.ofFinite _
open JacquetLanglands GeneralLinear BaseChange Langlands.Analysis CharacterSeparation
open scoped _root_.InnerProductSpace
local notation "P" => Global.FinitePlace K
local notation "Tw" => fun v : P => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "ι" => fun v : P => kpFinitePlaceTwistedAdelicEmbedding hζ v c C.hc C.ρ C.hJ C.s C.hs
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
variable {δ : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
  (hδ : IsKPQuotientRightInvariant C.datum C.rationalLift δ)
  (Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ)
  (e : ∀ v : Global.FinitePlace K, FiniteCompletion K v ≃+* (NumberField.HeightOneSpectrum.adicAbv K v).Completion)
  (S : CuspidalOperatorRealization K r)
local notation "L" => fun v : P => IsKPFinitePlaceGlobalLift hζ v c C.hc C.ρ C.hJ C.s C.hs
  C.ε.val C.ε.property e δ hδ S
local notation "A" => Submodule ℂ (Lp ℂ 2 δ)
local notation "F" => fun v : P => (HeightOneSpectrum.adicAbv K v).Completion
private local instance (v : P) : CharZero ((F) v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

omit [CompactSpace (AdeleQuotient K)] in
/-- A nonzero common character yields a single irreducible isotypic model. -/
theorem shareLocalType_of_character_eq (v : P) (R : LocalSplitData (projection ((Tw) v))) :
  letI := R.topology
  letI := R.isTopologicalGroup
  letI := R.t2Space
  letI := R.locallyCompactSpace
  letI := R.totallyDisconnectedSpace
  letI : MeasurableSpace ((Tw) v).Extension := borel _
  haveI : BorelSpace ((Tw) v).Extension := ⟨rfl⟩
  ∀ (μ : Measure ((Tw) v).Extension) [μ.IsHaarMeasure],
    ∀ {X Y : A}, kpIsotypicCharacter μ hδ ((ι) v) X ≠ 0 →
      kpIsotypicCharacter μ hδ ((ι) v) X = kpIsotypicCharacter μ hδ ((ι) v) Y →
      C.ShareLocalType hδ v X Y := by
  let := R.topology
  let := R.isTopologicalGroup
  let := R.t2Space
  let := R.locallyCompactSpace
  let := R.totallyDisconnectedSpace
  let : MeasurableSpace ((Tw) v).Extension := borel _
  have : BorelSpace ((Tw) v).Extension := ⟨rfl⟩
  intro μ hμ X Y hx he
  have hy : kpIsotypicCharacter μ hδ ((ι) v) Y ≠ 0 := he ▸ hx
  obtain ⟨V,_,_,π,hπ,hX,hi⟩ := exists_isotypic_of_character_ne_zero μ hx
  obtain ⟨W,_,_,τ,hτ,hY,hj⟩ := exists_isotypic_of_character_ne_zero μ hy
  rw [kpIsotypicCharacter_eq μ hπ hX hi,kpIsotypicCharacter_eq μ hτ hY hj] at he
  obtain ⟨f⟩ := nonempty_equiv_of_distribution_eq μ hπ hτ hi hj he
  exact ⟨W,_,_,τ,hj,hX.of_equiv f,hY⟩

/-- Annihilate just the failures with the prescribed centre in the given
set. This permits the list of elliptic types to contain the target. -/
theorem HasFiniteEllipticTypes.avoiding_lift {v : P} {X : A} {E : Set A}
    (h : C.HasFiniteEllipticTypes v hδ E) (hu : ∀ z, ‖(Ω z : ℂ)‖ = 1)
    (hl : C.HasFiniteCharacterLifts e S Ω) (hv : HasKPAuxiliaryDiscreteSeries v (e v) S)
    (hz : HasKPCentralAction δ hδ Ω X) (hx : (L) v X) :
  ∀ R : LocalSplitData (projection ((Tw) v)),
    letI := R.topology
    letI := R.isTopologicalGroup
    letI := R.t2Space
    letI := R.locallyCompactSpace
    letI := R.totallyDisconnectedSpace
    letI : MeasurableSpace ((Tw) v).Extension := borel _
    haveI : BorelSpace ((Tw) v).Extension := ⟨rfl⟩
    ∀ (μ : Measure ((Tw) v).Extension) [μ.IsHaarMeasure],
      let χ := kpIsotypicCharacter μ hδ ((ι) v)
      ∃ y : SchwartzBruhat ((Tw) v).Extension, Function.support y ⊆ kpEllipticPowerLocus ((Tw) v) ∧
        χ X y ≠ 0 ∧ ∀ Z, HasKPCentralAction δ hδ Ω Z → ¬ (L) v Z → χ Z y ≠ 0 → Z ∉ E := by
  intro R
  let := R.topology
  let := R.isTopologicalGroup
  let := R.t2Space
  let := R.locallyCompactSpace
  let := R.totallyDisconnectedSpace
  let : MeasurableSpace ((Tw) v).Extension := borel _
  have : BorelSpace ((Tw) v).Extension := ⟨rfl⟩
  intro μ hμ
  obtain ⟨D,V,_,_,U,_,_,ρ,π,ht⟩ := hl v
  have ht' : C.IsFixedCentreTarget v e S R Ω ρ π :=
    ⟨ht.1,ht.2.1,ht.2.2.change_split (kpLocalTopology_eq
      (C.isHomeomorph_twisted v D) (C.isHomeomorph_twisted v R))⟩
  have hs : IsEssentiallySquareIntegrable π := by
    obtain ⟨U',_,_,τ,hτ,hi,hc⟩ := hv
    obtain ⟨f⟩ := hτ.nonempty_equiv (e v) ht.1 hi ht.2.2.2.2.1
    exact (isEssentiallySquareIntegrable_iff_of_equiv f).mp hc
  have his := (C.globalLift_iff_target_isotypic v e S R Ω ρ π ht' hz).mp hx
  let B := {Z ∈ E | HasKPCentralAction δ hδ Ω Z ∧ ¬ (L) v Z}
  have hf : C.HasFiniteEllipticTypes v hδ B :=
    ⟨fun Z hZ => h.1 Z hZ.1,fun R μ _ => (h.2 R μ).subset (Set.image_mono fun _ hZ => hZ.1)⟩
  obtain ⟨y,hy,hn,hkill⟩ := hf.avoiding C v hδ e S hu (fun _ hZ => hZ.2) R ρ π ht' hs μ
  refine ⟨y,hy,?_,fun Z hz' hl' hZ hE => hZ (hkill Z ⟨hE,hz',hl'⟩)⟩
  rwa [kpIsotypicCharacter_eq μ ht'.2.2.2.2.2.choose his ht'.2.2.1]

/-- Outside any prescribed lists of elliptic types, there are two single
and three pairwise distinct double failures with specified local overlaps. -/
def HasFiveExceptionalMembers (b w : P) (𝓑 : Set A) : Prop :=
  ∀ E F' : Set A, C.HasFiniteEllipticTypes b hδ E → C.HasFiniteEllipticTypes w hδ F' →
    let J := {Z ∈ 𝓑 | Z ∉ E ∧ Z ∉ F' ∧ C.HasExactExceptions hδ Ω e S {b,w} Z}
    ∃ X ∈ 𝓑, X ∉ E ∧ C.HasExactExceptions hδ Ω e S {b} X ∧
    ∃ Y ∈ 𝓑, Y ∉ F' ∧ C.HasExactExceptions hδ Ω e S {w} Y ∧
    ∃ K₁ ∈ J, ∃ K₂ ∈ J, ∃ K₃ ∈ J,
      K₁ ≠ K₂ ∧ K₁ ≠ K₃ ∧ K₂ ≠ K₃ ∧ C.ShareLocalType hδ w K₁ Y ∧
      C.ShareLocalType hδ b K₂ X ∧ C.ShareLocalType hδ b K₃ K₁

private theorem ne_of_opposite {α : Type} (f : α → ℝ) {x y : α}
    (hx : f x < 0) (hy : 0 < f y) : x ≠ y := by
  rintro rfl
  exact hx.not_ge hy.le

/-- A positive cancellation produces the five subspaces, even though
its indexing family may repeat individual subspaces. -/
theorem HasPositivePairedCancellation.five [IsFiniteMeasure δ] {b w : P} {𝓑 : Set A}
    (h : C.HasPositivePairedCancellation hδ Ω e S b w 𝓑) (hbw : b ≠ w)
    (hu : ∀ z, ‖(Ω z : ℂ)‖ = 1) (hl : C.HasFiniteCharacterLifts e S Ω)
    (hb : HasKPAuxiliaryDiscreteSeries b (e b) S) (hw : HasKPAuxiliaryDiscreteSeries w (e w) S) :
    C.HasFiveExceptionalMembers hδ Ω e S b w 𝓑 := by
  intro E F' he hf
  obtain ⟨I,X,B,W,J,hX,hB,hW,hJ,u,hu',v,hv',R,R',hp⟩ := h
  let := R.topology
  let := R.isTopologicalGroup
  let := R.t2Space
  let := R.locallyCompactSpace
  let := R.totallyDisconnectedSpace
  let : MeasurableSpace ((Tw) b).Extension := borel _
  have : BorelSpace ((Tw) b).Extension := ⟨rfl⟩
  let := R'.topology
  let := R'.isTopologicalGroup
  let := R'.t2Space
  let := R'.locallyCompactSpace
  let := R'.totallyDisconnectedSpace
  let : MeasurableSpace ((Tw) w).Extension := borel _
  have : BorelSpace ((Tw) w).Extension := ⟨rfl⟩
  obtain ⟨μ,hμ,ν,hν,hp⟩ := hp
  let χ := fun k => kpIsotypicCharacter μ hδ ((ι) b) (X k).val
  let ψ := fun k => kpIsotypicCharacter ν hδ ((ι) w) (X k).val
  have hs : HasKPTraceSeparation χ := by
    apply hasKPTraceSeparation_of_models μ
    intro k hk
    obtain ⟨V,_,_,π,hπ,ht,hir⟩ := exists_isotypic_of_character_ne_zero μ hk
    exact ⟨V,_,_,π,hπ,hir,kpIsotypicCharacter_eq μ hπ ht hir⟩
  have hs' : HasKPTraceSeparation ψ := by
    apply hasKPTraceSeparation_of_models ν
    intro k hk
    obtain ⟨V,_,_,π,hπ,ht,hir⟩ := exists_isotypic_of_character_ne_zero ν hk
    exact ⟨V,_,_,π,hπ,hir,kpIsotypicCharacter_eq ν hπ ht hir⟩
  have lv := (hW v hv').1 ⟨b,by simpa using hbw⟩
  have lu := (hB u hu').1 ⟨w,by simpa using hbw.symm⟩
  obtain ⟨y,hy,hy',hE⟩ := he.avoiding_lift C hδ Ω e S hu hl hb (hX v).2 lv R μ
  obtain ⟨t,ht,ht',hF⟩ := hf.avoiding_lift C hδ Ω e S hu hl hw (hX u).2 lu R' ν
  obtain ⟨i,hi,j,hj,k,hk,l,hl',m,hm,hpi,hqj,ek,el,em,hpk,hqk,hpl,hql,hpm,hqm⟩ :=
    hp.three_doubles hs hs' hy hy' ht ht'
  let p := fun Z => (kpIsotypicCharacter μ hδ ((ι) b) Z y / χ v y).re
  let q := fun Z => (kpIsotypicCharacter ν hδ ((ι) w) Z t / ψ u t).re
  have nz (a : I) (ha : p (X a).val ≠ 0) : χ a y ≠ 0 := by
    intro h0
    exact ha (by change (χ a y / χ v y).re = 0; simp [h0])
  have nz' (a : I) (ha : q (X a).val ≠ 0) : ψ a t ≠ 0 := by
    intro h0
    exact ha (by change (ψ a t / ψ u t).re = 0; simp [h0])
  have dbl (a : I) (ha : a ∈ J) (hp : p (X a).val ≠ 0) (hq : q (X a).val ≠ 0) :
      (X a).val ∈ {Z ∈ 𝓑 | Z ∉ E ∧ Z ∉ F' ∧ C.HasExactExceptions hδ Ω e S {b,w} Z} := by
    obtain ⟨ho,hnb,hnw⟩ := hJ a ha
    refine ⟨(X a).property,hE _ (hX a).2 hnb (nz a hp),hF _ (hX a).2 hnw (nz' a hq),
      (hX a).1,(hX a).2,ho,?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with hx|hx
    · rw [hx]
      exact ⟨hnb,C.star_of_isotypic_test hδ b R (hX a).1 (hX a).2 μ y hy (nz a hp)⟩
    rw [Finset.mem_singleton.mp hx]
    exact ⟨hnw,C.star_of_isotypic_test hδ w R' (hX a).1 (hX a).2 ν t ht (nz' a hq)⟩
  refine ⟨(X i).val,(X i).property,hE _ (hX i).2 (hB i hi).2 (nz i hpi.ne'),?_,
    (X j).val,(X j).property,hF _ (hX j).2 (hW j hj).2 (nz' j hqj.ne'),?_,
    (X k).val,dbl k hk hpk.ne hqk.ne',(X l).val,dbl l hl' hpl.ne' hql.ne,
    (X m).val,dbl m hm hpm.ne hqm.ne,ne_of_opposite p hpk hpl,
    (ne_of_opposite q hqm hqk).symm,(ne_of_opposite p hpm hpl).symm,?_,?_,?_⟩
  · refine ⟨(hX i).1,(hX i).2,(hB i hi).1,fun x hx => ?_⟩
    rw [Finset.mem_singleton.mp hx]
    exact ⟨(hB i hi).2,C.star_of_isotypic_test hδ b R (hX i).1 (hX i).2 μ y hy (nz i hpi.ne')⟩
  · refine ⟨(hX j).1,(hX j).2,(hW j hj).1,fun x hx => ?_⟩
    rw [Finset.mem_singleton.mp hx]
    exact ⟨(hW j hj).2,C.star_of_isotypic_test hδ w R' (hX j).1 (hX j).2 ν t ht (nz' j hqj.ne')⟩
  · refine C.shareLocalType_of_character_eq hδ w R' ν ?_ ek
    intro h0
    exact nz' k hqk.ne' (by change ψ k = 0 at h0; simp [h0])
  · refine C.shareLocalType_of_character_eq hδ b R μ ?_ el
    intro h0
    exact nz l hpl.ne' (by change χ l = 0 at h0; simp [h0])
  refine C.shareLocalType_of_character_eq hδ b R μ ?_ em
  intro h0
  exact nz m hpm.ne (by change χ m = 0 at h0; simp [h0])

end KPTraceCoverData
end Langlands.KazhdanPatterson
