import Langlands.Stabilization.Local.WeightedPadic.JacquetConstituents
import Langlands.Stabilization.Local.WeightedPadic.SourceJacquetActionProof
import Langlands.Stabilization.Local.WeightedPadic.InductionGenerationSpan
import Langlands.Stabilization.Local.WeightedPadic.GradedMackeyModel
import Langlands.Stabilization.Local.WeightedPadic.CuspidalTestStability
import Langlands.Representation.Exponents.TemperedIrreducibleUnitarizableProof
import Langlands.Representation.Exponents.NormalizedExponentAnalyticTemperedProof

/-! # From ordinary Jacquet constituents to twisted central spectra -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory

namespace Langlands.Stabilization.Local.WeightedPadic.TraceImage.Separation
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarmonicAnalysis BaseChange
open Aubert.General Aubert.General.RepresentedParabolic
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u

namespace Constituents

section Socle

open Classification

variable {G : Type} [Group G] {V : Type u} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ G V} (θ : G ≃* G) (χ : G →* ℂˣ) (T : Module.End ℂ V)
  (hT : ∀ g v, ρ (θ g) (T v) = (χ g : ℂ) • T (ρ g v))

private def image (hT : ∀ g v, ρ (θ g) (T v) = (χ g : ℂ) • T (ρ g v)) (S : Subrepresentation ρ) : Subrepresentation ρ where
  toSubmodule := S.toSubmodule.map T
  apply_mem_toSubmodule g v hv := by
    obtain ⟨g, rfl⟩ := θ.surjective g
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hv
    rw [hT]
    exact Submodule.smul_mem _ _ (Submodule.mem_map_of_mem (S.apply_mem_toSubmodule g hw))

private def preimage (hT : ∀ g v, ρ (θ g) (T v) = (χ g : ℂ) • T (ρ g v)) (S : Subrepresentation ρ) : Subrepresentation ρ where
  toSubmodule := S.toSubmodule.comap T
  apply_mem_toSubmodule g v hv := by
    rw [Submodule.mem_comap] at hv ⊢
    rw [← inv_smul_smul₀ (χ g).ne_zero (T (ρ g v)), ← hT]
    exact Submodule.smul_mem _ _ (S.apply_mem_toSubmodule (θ g) hv)

include hT in
private theorem atom {S : Subrepresentation ρ} (hS : IsAtom S) :
    image θ χ T hT S = ⊥ ∨ IsAtom (image θ χ T hT S) := by
  by_cases h0 : image θ χ T hT S = ⊥
  · exact Or.inl h0
  refine Or.inr ⟨h0, fun R hR => ?_⟩
  let C : Subrepresentation ρ := preimage θ χ T hT R ⊓ S
  have hCS : C ≤ S := inf_le_right
  rcases (hS.le_iff.mp hCS) with hC | hC
  · apply Subrepresentation.toSubmodule_injective
    refine (Submodule.eq_bot_iff _).mpr fun r hr => ?_
    have hr' : r ∈ (image θ χ T hT S).toSubmodule := hR.le hr
    obtain ⟨s, hs, rfl⟩ := Submodule.mem_map.mp hr'
    have hsC : s ∈ C.toSubmodule := ⟨hr, hs⟩
    rw [hC] at hsC
    have hs0 : s = 0 := (Submodule.mem_bot ℂ).mp hsC
    rw [hs0, map_zero]
  · exfalso
    apply hR.not_ge
    intro r hr
    obtain ⟨s, hs, rfl⟩ := Submodule.mem_map.mp hr
    have hsC : s ∈ C.toSubmodule := by rw [hC]; exact hs
    exact hsC.1

include hT in
private theorem stable :
    (socle ρ).toSubmodule.map T ≤ (socle ρ).toSubmodule := by
  rw [socle_eq_iSup_atoms, Langlands.Subrepresentation.toSubmodule_iSup, Submodule.map_iSup]
  refine iSup_le fun S => ?_
  rcases atom θ χ T hT S.property with h | h
  · have h' : (S.val.toSubmodule.map T) = ⊥ := congrArg Subrepresentation.toSubmodule h
    rw [h']
    exact bot_le
  · exact le_iSup (fun S : {S : Subrepresentation ρ // IsAtom S} => S.val.toSubmodule)
      ⟨image θ χ T hT S.val, h⟩

end Socle

section Distribution

open Classification
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]
  (θ : G ≃* G) (χ : G →* ℂˣ) (L : Submodule ℂ (Distribution G))
  (B : SmoothRep.{0,0,u} ℂ G)
  (blocks : ∀ (D : SmoothRep.{0,0,u} ℂ G) (hD : D.IsAdmissible),
    D.IsIrreducible → SmoothRep.IsSubquotient D B →
    ∀ A : Module.End ℂ D, (∀ g v, D.representation (θ g) (A v) =
      (χ g : ℂ) • A (D.representation g v)) → twistedDistribution μ D.representation hD A ∈ L)

include blocks in
private theorem semisimple (Q : SmoothRep.{0,0,u} ℂ G) (hQ : Q.IsAdmissible)
    (hlen : Q.HasFiniteLength) [IsSemisimpleModule (MonoidAlgebra ℂ G) Q.representation.asModule]
    (C : SmoothRep.{0,0,u} ℂ G) (i : Q.representation.IntertwiningMap C.representation)
    (hi : Function.Injective i) (p : B.representation.IntertwiningMap C.representation)
    (hp : Function.Surjective p) (T : Module.End ℂ Q)
    (hT : ∀ g v, Q.representation (θ g) (T v) = (χ g : ℂ) • T (Q.representation g v)) :
    twistedDistribution μ Q.representation hQ T ∈ L := by
  let := (isFiniteLength_iff_isNoetherian_isArtinian.mp hlen).1
  obtain ⟨n, S, q, hS, hsum⟩ := exists_irreducible_diagonal_resolution Q.representation
  let π (k : Fin n) := (S k).toRepresentation
  let j (k : Fin n) : (π k).IntertwiningMap Q.representation :=
    ⟨(S k).toSubmodule.subtype, fun _ => rfl⟩
  have hπ (k : Fin n) : IsAdmissible (π k) :=
    isAdmissible_of_injective (j k) Subtype.val_injective hQ
  rw [twistedDistribution_eq_sum_diagonal μ _ hQ π hπ j q hsum]
  apply Submodule.sum_mem
  intro k _
  let D := SmoothRep.of (π k) (hπ k).1
  refine blocks D (hπ k) (FiniteIndexRestriction.isIrreducible_toRepresentation_of_isAtom _ (hS k))
    (CuspidalProductContragredient.isSubquotient_of_injective_of_surjective
      (SmoothRep.ofHom (i.comp (j k))) (hi.comp Subtype.val_injective) (SmoothRep.ofHom p) hp) _ ?_
  intro g v
  change π k (θ g) (q k (T (j k v))) = (χ g : ℂ) • q k (T (j k (π k g v)))
  rw [← (q k).isIntertwining, hT, map_smul, (j k).isIntertwining]

include blocks in
private theorem devissage (hfin : B.HasFiniteLength)
    (Q : SmoothRep.{0,0,u} ℂ G) (hQ : Q.IsAdmissible)
    (p : B.representation.IntertwiningMap Q.representation) (hp : Function.Surjective p)
    (T : Module.End ℂ Q)
    (hT : ∀ g v, Q.representation (θ g) (T v) = (χ g : ℂ) • T (Q.representation g v)) :
    twistedDistribution μ Q.representation hQ T ∈ L := by
  classical
  have hcofinal (U : OpenSubgroup G) :
      ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧ K ≤ U := by
    obtain ⟨K, hKU, hK, _⟩ := Hecke.TestFunction.commonCompactOpenBiInvariance G ∅ U
    exact ⟨K, hK, hKU⟩
  have hBnoeth := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfin).1
  let e := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := B.representation)
  have hWF : WellFounded (fun S T : Subrepresentation B.representation => T < S) :=
    e.dual.toOrderEmbedding.wellFounded hBnoeth.wf
  have hquotient (S : Subrepresentation B.representation) :
      ∀ (Q : SmoothRep.{0,0,u} ℂ G) (hQ : Q.IsAdmissible)
        (p : B.representation.IntertwiningMap Q.representation),
        Function.Surjective p → p.ker = S →
        ∀ T : Module.End ℂ Q,
        (∀ g v, Q.representation (θ g) (T v) = (χ g : ℂ) • T (Q.representation g v)) →
        twistedDistribution μ Q.representation hQ T ∈ L := by
    induction S using hWF.induction with
    | h S ih =>
      intro Q hQ p hp hker T hT
      cases subsingleton_or_nontrivial Q with
      | inl hz =>
        have hzero : T = 0 := LinearMap.ext fun _ => hz.elim _ _
        rw [hzero]
        have hz' : twistedDistribution μ Q.representation hQ 0 = 0 := by
          simpa only [zero_smul] using twistedDistribution_smul μ Q.representation hQ 0 0
        exact hz'.symm ▸ L.zero_mem
      | inr hn =>
        have hfQ : Q.HasFiniteLength :=
          hfin.of_surjective (f := Representation.IntertwiningMap.equivLinearMapAsModule _ _ p) hp
        let := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfQ).2
        let R := socle Q.representation
        let U := Q.subrepresentation R
        let C := Q.quotient R
        let j : U.representation.IntertwiningMap Q.representation := SmoothRep.hom (Q.subtype R)
        let q : Q.representation.IntertwiningMap C.representation := SmoothRep.hom (Q.mkQ R)
        have hj := Q.subtype_injective R
        have hq := Q.mkQ_surjective R
        have hseq : LinearMap.range j.toLinearMap = LinearMap.ker q.toLinearMap := by
          change LinearMap.range R.toSubmodule.subtype = LinearMap.ker R.toSubmodule.mkQ
          rw [Submodule.range_subtype, Submodule.ker_mkQ]
        obtain ⟨hU, hC⟩ :=
          (isAdmissible_iff_of_shortExact hcofinal j q hj hq hseq Q.isSmooth).mp hQ
        have hR : ∀ v ∈ R.toSubmodule, T v ∈ R.toSubmodule := fun v hv =>
          stable θ χ T hT (Submodule.mem_map_of_mem hv)
        rw [twistedDistribution_shortExact μ hU hQ hC j q hj hq hseq
          (subrepresentationRestrictEnd R T hR) T (quotientDescendEnd R T hR)
          (LinearMap.ext fun _ => rfl) (LinearMap.ext fun _ => rfl)]
        apply L.add_mem
        · have hfU : U.HasFiniteLength := hfQ.of_injective
            (f := Representation.IntertwiningMap.equivLinearMapAsModule _ _ j) hj
          let : IsSemisimpleModule (MonoidAlgebra ℂ G) U.representation.asModule :=
            isSemisimpleModule_socle Q.representation
          refine semisimple μ θ χ L B blocks U hU hfU Q j hj p hp _ ?_
          intro g x
          exact Subtype.ext (hT g x.val)
        · let p' := q.comp p
          have hlt : S < p'.ker := by
            rw [← hker]
            have hle : p.ker ≤ p'.ker := by
              intro x hx
              change p x = 0 at hx
              change q (p x) = 0
              rw [hx, map_zero]
            refine lt_of_le_of_ne hle ?_
            intro heq
            have hRne : R.toSubmodule ≠ ⊥ := fun h =>
              socle_ne_bot_of_artinian (ρ := Q.representation)
                (Subrepresentation.toSubmodule_injective h)
            obtain ⟨v, hv, hvne⟩ := R.toSubmodule.ne_bot_iff.mp hRne
            obtain ⟨x, hx⟩ := hp v
            have hxp : x ∈ p'.ker := by
              change R.toSubmodule.mkQ (p x) = 0
              rw [hx]
              exact (Submodule.Quotient.mk_eq_zero (p := R.toSubmodule)).mpr hv
            have hx0 : p x = 0 := show x ∈ p.ker from heq ▸ hxp
            exact hvne (hx.symm.trans hx0)
          refine ih p'.ker hlt C hC p' (hq.comp hp) rfl _ ?_
          intro g x
          obtain ⟨v, rfl⟩ := hq x
          have h := congrArg q (hT g v)
          rw [map_smul] at h
          exact h
  exact hquotient _ Q hQ p hp rfl T hT

end Distribution

open scoped CategoryTheory.MonObj

open private Generation.Diagonal.normalize from
  Langlands.Stabilization.Local.WeightedPadic.InductionGenerationSpan
open private Graded.Cells.half_ratio from
  Langlands.Stabilization.Local.WeightedPadic.GradedMackeyModel

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M N : SourceSpace F}

local notation "N₀" => rationalPoints N.G
local notation "θ₀" => rationalPoints.mapEquiv N.α

private theorem spectral (z : Subgroup.center N₀) (s : Set ℂ)
    (B : SmoothRep.{0,0,u} ℂ N₀) (hB : B.IsAdmissible) (hz : ActsIn z s B)
    (A : Module.End ℂ B) :
    twistedDistribution N.D.dg B.representation hB A ∈ centralSpectrum N z s := by
  obtain ⟨c, hc, ha⟩ := hz
  refine Submodule.mem_iSup_of_mem c (Submodule.mem_iSup_of_mem hc ?_)
  apply Module.End.eigenspace_le_maxGenEigenspace
  apply Module.End.mem_eigenspace_iff.mpr
  apply LinearMap.ext
  intro f
  exact twistedDistribution_leftTranslate_of_smul N.D.dg B.representation hB A ha f

private theorem unitary [CharZero F] [NonarchimedeanGroup N₀] (hN : AdmissibleCharacter N)
    (B : SmoothRep.{0,0,u} ℂ N₀) (hB : B.IsAdmissible) (hi : B.IsIrreducible)
    (ht : IsNormalizedExponentTempered N.D.reductive B)
    (A : B ≃ₗ[ℂ] B) (hA : ∀ g v, B.representation (θ₀ g) (A v) =
      (N.D.ω g : ℂ) • A (B.representation g v)) :
    twistedDistribution N.D.dg B.representation hB A.toLinearMap ∈ tempered.{u} N := by
  obtain ⟨b⟩ := temperedIrreducibleUnitarizable F N.G N.D.reductive B hi ht
  obtain ⟨c, hc⟩ := Generation.Diagonal.normalize hB hi b θ₀ N.D.ω hN.1 A hA
  have hl := SmoothRep.hasFiniteLength_of_isIrreducible hi
  let σ : TemperedOmega.{u} N := {
    π := B
    admissible := hB
    length := hl
    A := c • A
    intertwines := by
      intro g v
      rw [LinearEquiv.smul_apply, LinearEquiv.smul_apply, map_smul, hA, smul_comm]
    unitary := ⟨b, hc⟩
    tempered := (normalizedExponentAnalyticTempered F N.G N.D.reductive B hB hl ⟨b⟩).mp ht }
  have hm : σ.trace ∈ tempered.{u} N := Submodule.subset_span ⟨σ, rfl⟩
  change twistedDistribution N.D.dg B.representation hB ((c : ℂ) • A.toLinearMap) ∈ _ at hm
  erw [twistedDistribution_smul N.D.dg B.representation hB (c : ℂ) A.toLinearMap] at hm
  simpa only [inv_smul_smul₀ c.ne_zero] using (tempered.{u} N).smul_mem (c : ℂ)⁻¹ hm

private theorem tempered_block [CharZero F] [NonarchimedeanGroup N₀] (hN : AdmissibleCharacter N)
    (B : SmoothRep.{0,0,u} ℂ N₀) (hB : B.IsAdmissible) (hi : B.IsIrreducible)
    (ht : IsNormalizedExponentTempered N.D.reductive B)
    (A : Module.End ℂ B) (hA : ∀ g v, B.representation (θ₀ g) (A v) =
      (N.D.ω g : ℂ) • A (B.representation g v)) :
    twistedDistribution N.D.dg B.representation hB A ∈ tempered.{u} N := by
  let T : (twist N.D.ω B.representation).IntertwiningMap
      (B.representation.comp (θ₀).toMonoidHom) :=
    ⟨A, fun g => by
      apply LinearMap.ext
      intro v
      change A ((N.D.ω g : ℂ) • B.representation g v) = B.representation (θ₀ g) (A v)
      rw [map_smul, hA]⟩
  let := (isIrreducible_twist_iff N.D.ω B.representation).mpr hi
  let := Induction.isIrreducible_comp_of_surjective B.representation (θ₀).toMonoidHom
    (θ₀).surjective hi
  change twistedDistribution N.D.dg B.representation hB T.toLinearMap ∈ _
  rcases Representation.IsIrreducible.bijective_or_eq_zero T with h | h
  · exact unitary hN B hB hi ht (T.ofBijective h).toLinearEquiv hA
  · rw [h]
    have hz : twistedDistribution N.D.dg B.representation hB 0 = 0 := by
      simpa only [zero_smul] using twistedDistribution_smul N.D.dg B.representation hB 0 0
    exact hz.symm ▸ (tempered.{u} N).zero_mem

set_option maxHeartbeats 800000 in
private theorem identify (Q : SourceLevi M N) (τ : TemperedOmega.{u} M) :
    let U := Q.L.chart.U
    let q := Jacquet.mk τ.π.representation U
    ∀ σ : Representation ℂ N₀ (Jacquet.Coinvariants τ.π.representation U),
      (∀ m v, σ m (q v) = ((Q.L.chart.root 1 : ℂ) / (Q.L.chart.root m : ℂ)) •
        q (τ.π.representation (Q.L.chart.i m) v)) →
      Nonempty ((ordinaryJacquet Q τ).representation.Equiv σ) := by
  let : NonarchimedeanGroup (rationalPoints M.G) := Plancherel.rationalPoints_nonarchimedeanGroup M.G
  dsimp only
  rw [Q.L.range]
  intro σ hσ
  let U := pointImage (Q.L.radical ≫ Q.L.incl)
  let H := pointImage (Q.L.levi ≫ Q.L.incl)
  have hU : IsClosed (U : Set (rationalPoints M.G)) := isClosed_pointImage_comp Q.L.incl Q.L.radical
    Q.L.parabolic.isClosedSubgroup Q.L.unipotent.1.isClosedSubgroup
  have hn : H ≤ Subgroup.normalizer U :=
    pointImage_le_normalizer Q.L.incl Q.L.levi Q.L.radical Q.L.unipotent
  let e := leviPointsEquiv Q.L.incl Q.L.levi Q.L.parabolic Q.L.rational
  let δ := (HaarModulus.closedInverseHalfCharacter U hU H hn).comp e.toMonoidHom
  let π := Langlands.twist δ ((Jacquet.action τ.π.representation U H hn).comp e.toMonoidHom)
  have heq : σ = π := by
    apply MonoidHom.ext
    intro m
    apply LinearMap.ext
    intro w
    obtain ⟨v, rfl⟩ := Jacquet.mk_surjective τ.π.representation U w
    have hd : (δ m : ℂ) = (Q.L.chart.root 1 : ℂ) / (Q.L.chart.root m : ℂ) := by
      change (((HaarModulus.closedHalfCharacter U hU H hn (e m))⁻¹ : ℂˣ) : ℂ) = _
      rw [Units.val_inv_eq_inv_val, Graded.Cells.half_ratio Q U Q.L.range hU hn m, inv_div]
    rw [hσ, ← hd, Q.L.points]
    rfl
  rw [heq]
  exact ⟨SmoothRep.pullbackEquiv e (normalizedJacquetOrdinaryEquiv U H hU hn τ.π)⟩

private theorem jacquet [CharZero F] (Q : SourceLevi M N) (τ : TemperedOmega.{u} M)
    (L : Submodule ℂ (Dist N))
    (blocks : ∀ (B : SmoothRep.{0,0,u} ℂ N₀) (hB : B.IsAdmissible),
      B.IsIrreducible → SmoothRep.IsSubquotient B (ordinaryJacquet Q τ) →
      ∀ A : Module.End ℂ B, (∀ g v, B.representation (θ₀ g) (A v) =
        (N.D.ω g : ℂ) • A (B.representation g v)) → twistedDistribution N.D.dg B.representation hB A ∈ L) :
    ∃ t, Graded.IsJacquetTrace Q τ.π.representation τ.A.toLinearMap t ∧ t ∈ L := by
  obtain ⟨σ, T, hσ, _, hq, hT, htw⟩ := sourceJacquetAction Q τ.π τ.length τ.A.toLinearMap τ.intertwines
  obtain ⟨e⟩ := identify Q τ σ hq
  let : NonarchimedeanGroup (rationalPoints M.G) := Plancherel.rationalPoints_nonarchimedeanGroup M.G
  have hl : (ordinaryJacquet Q τ).HasFiniteLength := leviJacquetFiniteLength F M.G M.D.reductive
    _ _ _ Q.L.incl Q.L.levi Q.L.radical Q.L.parabolic Q.L.rational Q.L.unipotent Q.L.decomposition
    τ.π τ.length
  refine ⟨_, ⟨σ, hσ, T, hq, hT, rfl⟩, ?_⟩
  exact devissage N.D.dg θ₀ N.D.ω L (ordinaryJacquet Q τ) blocks hl
    (SmoothRep.of σ hσ.1) hσ e.toIntertwiningMap e.toLinearEquiv.surjective T htw

end Constituents

open scoped CategoryTheory.MonObj

/-- The two bounds on ordinary constituents pass to the twisted Jacquet traces. -/
theorem constituentReduction : ConstituentReduction.{u} := by
  intro h F _ _ _ _ _ M N hM hN Q hd
  let : NonarchimedeanGroup (rationalPoints N.G) := Plancherel.rationalPoints_nonarchimedeanGroup N.G
  obtain ⟨R, z, hr, hspec⟩ := h hM hN Q hd
  refine ⟨R, z, hr, fun τ hi => ⟨Constituents.jacquet Q τ _ ?_, Constituents.jacquet R τ _ ?_⟩⟩
  · intro B hB hb hq A hA
    rcases (hspec τ hi B hB hb).1 hq with ht | hz
    · exact Submodule.mem_sup_left (Constituents.tempered_block hN B hB hb ht A hA)
    · exact Submodule.mem_sup_right (Constituents.spectral z _ B hB hz A)
  · intro B hB hb hq A _
    exact Constituents.spectral z _ B hB ((hspec τ hi B hB hb).2 hq) A

end Langlands.Stabilization.Local.WeightedPadic.TraceImage.Separation
