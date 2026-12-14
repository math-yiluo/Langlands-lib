import Langlands.Shimura.Unitary.HarrisClozelSpectrumTest
import Langlands.Shimura.Unitary.HarrisClozelChartSelection

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.HarmonicAnalysis Langlands.Analysis
open Langlands.TraceFormula Langlands.TraceFormula.L2Factorization Langlands.Hecke

namespace Langlands.Shimura.HarrisClozel

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [∀ v : Global.FinitePlace F, TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr v))]
  (hG : IsConnectedReductive G)
  (U : ∀ v : Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v)))
  (hU : ∀ v, IsCompact (U v : Set (PlaceGroupPoints F G (.inr v))))
  (μp : ∀ v : Global.FinitePlace F, Measure (PlaceGroupPoints F G (.inr v)))
  [∀ v, (μp v).IsHaarMeasure] (μinf : Measure (InfiniteAdelicGroupPoints F G))
  (S : Finset (Global.FinitePlace F))

open Langlands.Global.AdelicFunctoriality Langlands.Automorphic.Unramified.WeakInduction
namespace SpectrumTest
variable {hG U hU μp μinf S} [μinf.IsHaarMeasure]

/-- The good local Hecke characters determine this summand among the terms
of nonzero weight. -/
def Isolated {D : TraceSpectrum hG U hU μp μinf S} (X : SpectrumTest D)
    (i : D.parts) (hi : X.coeff i ≠ 0) : Prop :=
  ∀ (k : D.parts) (hk : X.coeff k ≠ 0),
    (∀ w, X.eigenvalue k hk w = X.eigenvalue i hi w) → k = i

variable {G₀ : GroupScheme (Spec (CommRingCat.of ℚ))}
  [IsAffine G₀.X.left] [LocallyOfFiniteType G₀.X.hom]
  [∀ q : Global.FinitePlace ℚ, TotallyDisconnectedSpace (PlaceGroupPoints ℚ G₀ (.inr q))]
  {hG₀ : IsConnectedReductive G₀}
  {K : ∀ q : Global.FinitePlace ℚ, OpenSubgroup (PlaceGroupPoints ℚ G₀ (.inr q))}
  {hK : ∀ q, IsCompact (K q : Set (PlaceGroupPoints ℚ G₀ (.inr q)))}
  {νp : ∀ q : Global.FinitePlace ℚ, Measure (PlaceGroupPoints ℚ G₀ (.inr q))}
  [∀ q, (νp q).IsHaarMeasure] {νinf : Measure (InfiniteAdelicGroupPoints ℚ G₀)}
  [νinf.IsHaarMeasure] {t : Finset (Global.FinitePlace ℚ)}
  {D : TraceSpectrum hG U hU μp μinf (numberFieldExceptionalPreimage (L := F) t)}
  {R : TraceSpectrum hG₀ K hK νp νinf t} (X : SpectrumTest D) (Y : SpectrumTest R)
  {C H : AwayPlaces ℚ t → Type*} [∀ q, Monoid (H q)]
  (M : ∀ q : AwayPlaces ℚ t, C q → ∀ w : FinitePlacesAbove F q.1, H q →*
    HeckeAlgebra.Corner (μp w.1) (U w.1) (hU w.1))
  (N : ∀ q : AwayPlaces ℚ t, C q → H q →* HeckeAlgebra.Corner (νp q.1) (K q.1) (hK q.1))

local notation "Q" => AwayPlaces ℚ t
local notation "CD[" w "]" => HeckeAlgebra.Corner (μp w) (U w) (hU w)

/-- Comparison of twisted traces on the two spectra, allowing the multiplier
to depend on the choices of maps and on the added support. -/
def TraceComparison : Prop :=
  ∀ (c : ∀ q, C q) (T : Finset Q), ∃ d : ℂ, d ≠ 0 ∧ ∀ a : ∀ q, H q, ∃ z : ℂ,
    X.HasTrace (primeBlockSupport F t T) (D.blockCorners (fun q => M q (c q)) a) (d * z) ∧
    Y.HasTrace T (fun q => N q (c q) (a q)) z

/-- An isolated term of nonzero weight forces a term on the other side whose
local eigenvalues agree for all local choices away from a finite set. -/
theorem exists_eigenvalue_match (hc : ∀ q, C q)
    (hstar : ∀ (q : Q) (c : C q) (a : H q), ∃ b : H q,
      (∀ w, M q c w b = star (M q c w a)) ∧ N q c b = star (N q c a))
    (hsep : ∀ (q : Q) (c : C q) (χ χ' : ∀ w : FinitePlacesAbove F q.1, CD[w.1] →ₐ[ℂ] ℂ),
      (∀ a, (∏ w, χ w (M q c w a)) = ∏ w, χ' w (M q c w a)) → χ = χ')
    (he : X.TraceComparison Y M N) (i : D.parts) (hi : X.coeff i ≠ 0) (hiso : X.Isolated i hi) :
    ∃ (j : R.parts) (hj : Y.coeff j ≠ 0), ∀ᶠ q : Q in Filter.cofinite, ∀ (c : C q) (a : H q),
      Y.eigenvalue j hj q (N q c a) =
        ∏ w, X.eigenvalue i hi (primeBlockEquiv F t ⟨q, w⟩) (M q c w a) := by
  let χ := fun (c : ∀ q, C q) => D.blockCharacter (fun q => M q (c q))
  let ψ := fun (c : ∀ q, C q) (j : R.parts) (q : Q) => (R.character j q.1).comp (N q (c q))
  let P := fun (j : R.parts) (q : Q) (c : C q) => ∀ a : H q,
    R.character j q.1 (N q c a) = ∏ w, D.character i w.1 (M q c w a)
  have h : ∃ j, Y.coeff j ≠ 0 ∧ ∀ᶠ q in Filter.cofinite, ∀ c, P j q c := by
    refine exists_matching_summand_cofinite Y.coeff P χ ψ X.coeff hc ?_ ?_ ?_ i hi ?_ ?_
    · intro c q a
      obtain ⟨B, hB⟩ := D.bound_blockCharacter (fun q => M q (c q)) q a
      refine ⟨max B (max 1 (∫ g, ‖N q (c q) a g‖ ∂(νp q.1))),
        fun k => le_max_of_le_left (hB k), fun j => ?_⟩
      exact le_max_of_le_right (R.norm_character_le j q.1 _)
    · intro c q a
      obtain ⟨b, hb, hb'⟩ := hstar q (c q) a
      refine ⟨b, D.blockCharacter_star (fun q => M q (c q)) q a b hb, fun j => ?_⟩
      exact (congrArg (R.character j q.1) hb').trans (R.character_star j q.1 _)
    · intro c T
      obtain ⟨d, hd, ht⟩ := he c T
      refine ⟨d, hd, fun a => ?_⟩
      obtain ⟨z, hx, hy⟩ := ht a
      exact ⟨z, X.hasSum_blocks (fun q => M q (c q)) T a hx, Y.hasSum T _ hy⟩
    · intro c k hk hne
      exact hiso k hne (X.eigenvalue_eq_of_blocks (fun q => M q (c q))
        (fun q => hsep q (c q)) k i hne hi hk)
    · exact fun _ _ _ h q a => DFunLike.congr_fun (h q) a
  obtain ⟨j, hj, hm⟩ := h
  refine ⟨j, hj, hm.mono fun q hq c a => ?_⟩
  refine (DFunLike.congr_fun (Y.character_eq j hj q) _).symm.trans ((hq c a).trans ?_)
  exact Finset.prod_congr rfl fun w _ =>
    DFunLike.congr_fun (X.character_eq i hi (primeBlockEquiv F t ⟨q, w⟩)) (M q c w a)

end SpectrumTest
end Langlands.Shimura.HarrisClozel
