import Langlands.Covering.KazhdanPatterson.KPRankTwoWeylLimit
import Langlands.Covering.KazhdanPatterson.KPRankTwoWeylLine
import Langlands.Global.StandardChamberWeylRealization
import Langlands.Global.AdelicWavePacketCorootDenominators

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8192

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions

local notation "X₁" => (Fin 1 → ℝ)
variable {F : Type} [Field F] [NumberField F]
  {G P M : GroupScheme (Spec (CommRingCat.of F))}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine P.X.left] {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left]
  {l : M ⟶ P} {a : A.toGrp ⟶ M} (r : ParabolicRootPresentation p l a)
  (hG : IsConnectedReductive G) {π : P ⟶ M} (hπ : l ≫ π = 𝟙 M)
  (er : X₁ ≃ₗ[ℝ] relativeParameterSpace (F := F) p)

local notation "W₀" => (Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)

include r hG hπ in
/-- Reindex any exhaustive, irredundant list of self parameters by the two signs. -/
theorem exists_signIndex {w : W₀} {c : M ⟶ M} (hw : IsWeylConjugation p l p l w c)
    (hne : weylParameter l c π ≠ weylParameter l (𝟙 M) π)
    {Idx : Type} {u : Idx → W₀} {d : Idx → (M ⟶ M)}
    (hd : ∀ j, IsWeylConjugation p l p l (u j) (d j))
    (hinj : Function.Injective (fun j => weylParameter l (d j) π))
    (hsur : ∀ σ ∈ weylParameterSet p l p l π, ∃ j, weylParameter l (d j) π = σ) :
    ∃ e : Bool ≃ Idx, ∀ b y, realWeylParameter l (d (e b)) π (er y) =
      (er (lineAction b y) : RealCharacterParameter F P) := by
  obtain ⟨hrep, hin, hout, hact⟩ := lineWeylEnumeration r hG hπ er hw hne
  let C (b : Bool) := cond b c (𝟙 M)
  choose j hj using fun b => hsur (weylParameter l (C b) π) ⟨_, _, hrep b, rfl⟩
  have hb : Function.Bijective j := by
    constructor
    · intro b b' he
      exact hin ((hj b).symm.trans ((congrArg (fun k => weylParameter l (d k) π) he).trans (hj b')))
    · intro k
      obtain ⟨b, he⟩ := hout _ ⟨_, _, hd k, rfl⟩
      exact ⟨b, hinj ((hj b).trans he)⟩
  refine ⟨Equiv.ofBijective j hb, fun b y => ?_⟩
  exact (DFunLike.congr_fun (realWeylParameter_eq_of_weylParameter_eq (hj b)) (er y).val).trans
    (hact b y).symm

omit [IsAffineHom G.X.hom] [IsAffine P.X.left] [IsClosedImmersion p.hom.hom.left] in
/-- The complex pairing in a truncated inner product is the signed frequency difference
in a coroot coordinate. -/
theorem signed_frequency {π' : P ⟶ M} {d d' : M ⟶ M} {b b' : Bool}
    (hd : ∀ y, realWeylParameter l d π (er y) = (er (lineAction b y) : RealCharacterParameter F P))
    (hd' : ∀ y, realWeylParameter l d' π' (er y) = (er (lineAction b' y) : RealCharacterParameter F P))
    (H : RealCharacterDual F P) (hH : ∀ y, realParameterPairing F P (er y).val H = y 0)
    (x y : X₁) :
    complexParameterPairing F P
      (weylParameter l d π (imaginaryParameter F P (er x).val) +
        weylParameter l d' π' (parameterConj F P (imaginaryParameter F P (er y).val))) H =
      Complex.I * ((lineAction b x 0 : ℂ) - (lineAction b' y 0 : ℂ)) := by
  rw [parameterConj_imaginaryParameter, map_neg, weylParameter_imaginaryParameter,
    weylParameter_imaginaryParameter, hd, hd', ← sub_eq_add_neg, ← map_sub,
    ChamberDecay.complexParameterPairing_imaginaryParameter, map_sub, LinearMap.sub_apply,
    hH, hH, Complex.ofReal_sub, mul_comm]

section Minimal
open Langlands.Global.ArthurParabolicSpaces Langlands.Global.ArthurTruncation
  Langlands.Aubert.General.RepresentedParabolic

variable {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  (J S : ArthurTruncation.StandardIndex hG hi ν)

include hν in
/-- A Weyl term starting at the minimal standard parabolic can only target it again. -/
theorem minimal_weyl_target (hJ : J.roots = ∅)
    {proj : Standard.parabolicScheme i ν S.roots ⟶ Standard.leviScheme i ν S.roots}
    (hp : Standard.leviToParabolic i ν S.roots ≫ proj = 𝟙 _)
    {w : W₀} {c : Standard.leviScheme i ν S.roots ⟶ Standard.leviScheme i ν J.roots}
    (hw : IsWeylConjugation (Standard.parabolicHom i ν J.roots) (Standard.leviToParabolic i ν J.roots)
      (Standard.parabolicHom i ν S.roots) (Standard.leviToParabolic i ν S.roots) w c) : S = J := by
  have hsub (U : ArthurTruncation.StandardIndex hG hi ν) : U.roots ⊆ simpleRelativeRoots i ν :=
    fun _ h => (mem_simpleFinset hG hi).mp ((Finset.mem_powerset.mp U.property) h)
  obtain ⟨u, -, hSJ, -⟩ := exists_relativeWeyl_of_isWeylConjugation i ν hG hi hν
    (hsub J) (hsub S) proj hp hw
  apply Subtype.ext
  apply Finset.coe_injective
  change S.roots = J.roots
  rw [hJ] at hSJ ⊢
  exact Set.eq_empty_of_forall_notMem fun α hα => hSJ α hα

end Minimal

section Sum
open Complex

/-- The imaginary denominator for an ordered pair of signs. -/
def signedDenom (b b' : Bool) (x y : ℝ) : ℂ :=
  I * ((lineAction b (fun _ => x) 0 : ℂ) - (lineAction b' (fun _ => y) 0 : ℂ))

private theorem signedDenom_ne {x y : ℝ} (hm : x - y ≠ 0) (hp : x + y ≠ 0) (b b' : Bool) :
    signedDenom b b' x y ≠ 0 := by
  apply mul_ne_zero I_ne_zero
  rw [← ofReal_sub, ofReal_ne_zero]
  cases b <;> cases b' <;> simp only [lineAction, id_eq, Pi.neg_apply] <;> grind

private theorem sum_signs (x y R : ℝ) (c : ℂ) (a : Bool → Bool → ℂ) :
    (∑ b, ∑ b', c * exp (R * signedDenom b b' x y) * a b b' / signedDenom b b' x y) =
      weylQuotient R (x - y) (c * a false false) (c * a true true) +
      weylQuotient R (x + y) (c * a false true) (c * a true false) := by
  have h₁ : signedDenom true true x y = -(I * ((x : ℂ) - y)) := by
    simp only [signedDenom, lineAction, Pi.neg_apply, ofReal_neg]; ring
  have h₂ : signedDenom true false x y = -(I * ((x : ℂ) + y)) := by
    simp only [signedDenom, lineAction, id_eq, Pi.neg_apply, ofReal_neg]; ring
  have h₃ : signedDenom false true x y = I * ((x : ℂ) + y) := by
    simp [signedDenom, lineAction]
  have h₄ : signedDenom false false x y = I * ((x : ℂ) - y) := rfl
  simp only [Fintype.sum_bool, h₁, h₂, h₃, h₄, weylQuotient, ofReal_sub, ofReal_add,
    mul_neg, div_neg, ← mul_assoc, sub_div]
  ring

/-- A sum over standard targets and two lists of Weyl maps reduces to the two paired
quotients when only one target occurs and the coordinates have the two signed actions. -/
theorem weylEstimate_of_sum {S : Type} [Fintype S] {U V : S → Type}
    [∀ s, Fintype (U s)] [∀ s, Fintype (V s)] (j : S)
    (e : Bool ≃ U j) (e' : Bool ≃ V j) (hj : ∀ s, U s → s = j)
    (c : S → ℂ) (Z D A : ∀ s, U s → V s → ℝ → ℝ → ℂ)
    (L R ε : ℝ) (J : ℝ → ℝ → ℂ)
    (hD : ∀ b b' x y, D j (e b) (e' b') x y = signedDenom b b' x y)
    (hZ : ∀ b b' x y, Z j (e b) (e' b') x y = R * signedDenom b b' x y)
    (h : ∀ x y, |x| ≤ L → |y| ≤ L → (∀ s t t', D s t t' x y ≠ 0) →
      ‖J x y - ∑ s, ∑ t, ∑ t', c s * exp (Z s t t' x y) * A s t t' x y / D s t t' x y‖ ≤ ε) :
    WeylEstimate L R ε J
      (fun x y => c j * A j (e false) (e' false) x y) (fun x y => c j * A j (e true) (e' true) x y)
      (fun x y => c j * A j (e false) (e' true) x y) (fun x y => c j * A j (e true) (e' false) x y) := by
  classical
  intro x y hx hy hm hp
  have hne : ∀ s t t', D s t t' x y ≠ 0 := by
    intro s t t'
    obtain rfl := hj s t
    obtain ⟨b, rfl⟩ := e.surjective t
    obtain ⟨b', rfl⟩ := e'.surjective t'
    rw [hD]
    exact signedDenom_ne hm hp b b'
  have H := h x y hx hy hne
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j) (fun s _ hs =>
    Finset.sum_eq_zero fun t _ => (hs (hj s t)).elim), ← Equiv.sum_comp e] at H
  simp_rw [← Equiv.sum_comp e', hD, hZ] at H
  exact (sum_signs x y R (c j) (fun b b' => A j (e b) (e' b') x y)) ▸ H

end Sum
end Langlands.KazhdanPatterson.RankTwoMoments
