import Langlands.BaseChange.Unitary.SimilitudeFibreTranslation
import Langlands.BaseChange.Unitary.SimilitudeTranslationNormOne

/-! # A norm criterion for translation at the stabilizing place -/
/-! # Translation of the adelic fibre in Gram coordinates -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open Langlands.CentralSimple
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.GroupScheme.SU3Root (conjugation conjugation_unique)
open Langlands.Shimura Langlands.Shimura.AlgebraInvolution.SchemeModel Langlands.TraceFormula
open Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj TensorProduct Classical

namespace Langlands.BaseChange.Unitary

open SimilitudeTorus

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 4200000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

variable {k M L B K P : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [Algebra.IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B]
  [Field K] [NumberField K] [Field P] [NumberField P]
  [Algebra k K] [Algebra K P] [Algebra M P] [Algebra k P]
  [IsScalarTower k K P] [IsScalarTower k M P] [Algebra.IsQuadraticExtension K P]
  [FiniteDimensional k K] [FiniteDimensional K P]
  {n l : ℕ} (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

local notation "s" => D.involution.involution
local notation "G" => globalSimilitudeGroup D.basis s
local notation "H" => restrictedSimilitudeGroup D.basis s L
local notation "j" => AffineWeil.unit k L G
local notation "τ" => unitGaloisAut k L G D.generator
local notation "Y" => normOneSubgroup k H
local notation "E[" R "]" => upperGramPoints D.basis s L R
local notation "p[" g "]" => fun x : Y => IsSimilitudeAdelicNormClass j τ l g x.val
local notation "ι" => Algebra.ofId k (Adeles k)
local notation "ea" => normQuotientEquivAdelic k K P

variable {g : RationalGroupPoints k (globalSimilitudeGroup D.basis D.involution.involution)}
  (C : SimilitudeRegularCentralizerFields D K P g)

local notation "Ref" => GramReference (R := k) (K := K) C.centralizer D.generator l

local notation "A" => Adeles k
local notation "supp[" u "]" => IsSimilitudeIdeleAt k K D.v₁ u
local notation "mk[" u "]" => (QuotientGroup.mk u : SimilitudeAdelicNormCohomology k K P)
local notation "co[" r "," y "," c "]" => IsTwistedGramCoordinate ((r).map ι) (E[A] (y).val) ((ea).symm c)
local notation "extQ" => normQuotientMap (K := K) (P := P) (cyclicInclusion k L (Adeles k))

omit [IsScalarTower k M P] [FiniteDimensional k K] in
private theorem translatePoint (r : Ref) (hd : ResolutionDescent k K P L A D.generator l)
    {v : Ideles K} (hv : extQ ((ea).symm mk[v]) = 1) (y : Y)
    (c : SimilitudeAdelicNormCohomology k K P) (hy : p[g] y) (hc : co[r,y,c]) :
    ∃ z : Y, p[g] z ∧ co[r,z,mk[v] * c] := by
  obtain ⟨x, hx, he⟩ := GramReference.translate C.involutionNorm D.cyclic (r.map ι) hd hc hv
  obtain ⟨z, rfl⟩ := (E[A]).surjective x
  have hn := orderedNorm_eq_of_upperGramPoints D (y := y.val) (z := z) he
  have hz := mem_normOne_of_orderedNorm_eq D (y := y) hn
  refine ⟨⟨z, hz⟩, IsSimilitudeAdelicNormClass.of_orderedNorm_eq hy hn, ?_⟩
  rw [_root_.map_mul]
  exact hx

/-- A supported idèle for each required symbol, trivial in the extended norm quotient,
produces both directions of the translation. -/
theorem hasStabilizerTranslation_of_supported (a : SimilitudeNormCohomologyMaps k K P M n l)
    (h : 2 ∣ n → 2 ∣ l → ∀ b : a.upperCocentre.ker, ∃ u : Ideles K,
      supp[u] ∧ similitudeObstructionOfIdele k K P u = b.val ∧ extQ ((ea).symm mk[u]) = 1) :
    HasStabilizerTranslation D C a := by
  intro hn hl b
  obtain ⟨u, hu, hb, he⟩ := h hn hl b
  refine ⟨u, hu, hb, ?_⟩
  intro r hd v hv
  apply translatePoint D C r hd
  rcases hv with rfl | hv
  · exact he
  · obtain rfl : v = u⁻¹ := hv
    rw [QuotientGroup.mk_inv, _root_.map_inv, _root_.map_inv, he, inv_one]

end Langlands.BaseChange.Unitary
