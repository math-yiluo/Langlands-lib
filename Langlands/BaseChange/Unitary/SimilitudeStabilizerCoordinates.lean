import Langlands.BaseChange.Unitary.SimilitudeStabilizerTransport
import Langlands.BaseChange.Unitary.SimilitudeGramInvariantClass
import Langlands.BaseChange.Unitary.SimilitudeTwistedLocalCoordinates

/-! # The local Gram quotient at the stabilizing place -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open Langlands.CentralSimple
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.GroupScheme.SU3Root (conjugation conjugation_unique)
open Langlands.Shimura Langlands.Shimura.AlgebraInvolution.SchemeModel Langlands.TraceFormula
open Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.BaseChange.Unitary

open SimilitudeTorus

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
open Langlands.Algebra (tensorNormUnits)

private theorem inclusion_eq {k K P B R : Type} [Field k] [Field K] [Field P]
    [Algebra k K] [Algebra K P] [Algebra k P] [IsScalarTower k K P]
    [Ring B] [Algebra k B] [Field R] [Algebra k R]
    {s : AlgebraInvolution k B} {g : s.similitudes}
    (e : P ≃ₐ[k] s.similitudeCentralizerAlgebra g) (b : (CentralizerAlgebra k K P R)ˣ) :
    let t := (Algebra.TensorProduct.cancelBaseChange k K K P R).restrictScalars k
    let i := (Subalgebra.val _).comp e.toAlgHom
    let j := (Algebra.TensorProduct.map (AlgHom.id k R) i).comp
      ((Algebra.TensorProduct.comm k P R).toAlgHom.comp t.toAlgHom)
    Units.map j.toMonoidHom b = gramCentralizerMap e b := by
  intro t i j
  suffices h : j = gramCentralizerInclusion e by rw [h]
  ext1 x
  induction x using TensorProduct.inductionOn with
  | tmul p a =>
    induction a using TensorProduct.inductionOn with
    | tmul a r => rfl
    | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
  | add b c hb hc => simp only [map_add, hb, hc]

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
local notation "τ" => unitGaloisAut k L G D.generator
local notation "Y" => normOneSubgroup k H
local notation "E[" R "]" => upperGramPoints D.basis s L R
variable {g : RationalGroupPoints k (globalSimilitudeGroup D.basis D.involution.involution)}
  (C : SimilitudeRegularCentralizerFields D K P g)
  {r : GramReference (R := Adeles k) (K := K) C.centralizer D.generator l}
  {c d : NormQuotient k K P (Adeles k)}

local notation "v₀" => (Sum.inr D.v₁ : Place k)
local notation "F₀" => FiniteCompletion k D.v₁
local notation "R" => AlgebraicClosure (F₀)
local notation "ι" => IsScalarTower.toAlgHom k (F₀) (R)
local notation "loc" => normQuotientMap (K := K) (P := P) (show Adeles k →ₐ[k] F₀ from adeleProjection k v₀)
local notation "el" => normQuotientEquivLocal k K P (F₀)
local notation "at₀[" x "]" => atPlace k H v₀ (x).val

variable [Algebra.IsPushout k M K P]

theorem stabilizerInvariant_iff {y z : Y}
    (hy : IsTwistedGramCoordinate r (E[Adeles k] y.val) c)
    (hz : IsTwistedGramCoordinate r (E[Adeles k] z.val) d)
    (a : SimilitudeLocalNormCohomology k K P (F₀)) :
    IsSimilitudeStabilizerInvariant D K P C y z a ↔ (el) (loc d) = a * (el) (loc c) := by
  let : FiniteDimensional k P := Module.Finite.trans K P
  have hd := resolutionDescent_field (R) K P D.cyclic
  have hs := tensorNormUnits_surjective_of_algClosed (M := M) (K := K) (P := P)
    (cyclicInclusion k L (R))
  let pr : Adeles k →ₐ[k] F₀ := adeleProjection k v₀
  have hy₀ : IsTwistedGramCoordinate (r.map pr) (E[F₀] at₀[y]) (normQuotientMap pr c) :=
    twistedGramCoordinate_atPlace D C v₀ hy
  have hz₀ : IsTwistedGramCoordinate (r.map pr) (E[F₀] at₀[z]) (normQuotientMap pr d) :=
    twistedGramCoordinate_atPlace D C v₀ hz
  have he (u : (FixedAlgebra k K (F₀))ˣ) (b : (CentralizerAlgebra k K P (R))ˣ)
      (hb : tensorNormUnits K P (FixedAlgebra k K (R)) b = fixedUnitMap K ι u) :=
    (stabilizer_equations_iff D.basis s L D.generator l g C.centralizer
      (F := F₀) at₀[y] at₀[z] b).trans
      (IsTwistedGramCoordinate.geometricInvariant_iff (F := F₀) C.involutionNorm D.cyclic hd hs
        hy₀ hz₀ hb)
  constructor
  · rintro ⟨w, h, u, b, hw, hh, rfl, hb, ht⟩
    have heq : loc d = (QuotientGroup.mk u : NormQuotient k K P (F₀)) * loc c := by
      refine (he u b hb).mp ⟨w, h, hw, hh, fun ρ => ?_⟩
      obtain ⟨t, h₁, h₂, h₃⟩ := ht ρ
      exact ⟨t, h₁.trans (inclusion_eq C.centralizer _), h₂, h₃⟩
    rw [heq, map_mul]
    rfl
  · obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective _ a
    intro hloc
    obtain ⟨b, hb⟩ := tensorNormUnits_surjective_of_algClosed (M := M) (K := K) (P := P)
      (AlgHom.id k (R)) (fixedUnitMap K ι u)
    have heq : loc d = (QuotientGroup.mk u : NormQuotient k K P (F₀)) * loc c := by
      apply (el).injective
      rw [map_mul]
      exact hloc
    obtain ⟨w, h, hw, hh, ht⟩ := (he u b hb).mpr heq
    refine ⟨w, h, u, b, hw, hh, rfl, hb, fun ρ => ?_⟩
    obtain ⟨t, h₁, h₂, h₃⟩ := ht ρ
    exact ⟨t, h₁.trans (inclusion_eq C.centralizer _).symm, h₂, h₃⟩

end Langlands.BaseChange.Unitary
