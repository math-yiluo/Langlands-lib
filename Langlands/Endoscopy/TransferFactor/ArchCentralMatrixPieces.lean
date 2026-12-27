import Langlands.Endoscopy.TransferFactor.ArchCentralFibreMatrix

/-! # Product measures with different source and target decompositions -/

noncomputable section
open CategoryTheory AlgebraicGeometry Matrix
open scoped CategoryTheory.MonObj ContDiff Manifold
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.TransferFactor.ArchCentral

universe u v w z

namespace Piece
variable {I J H : Type*} [Fintype I] [Fintype J] [Fintype H]
  {A : I → Type*} [∀ i, Fintype (A i)]
  (s : J → ℂ) (R : ∀ i, Matrix J (A i) ℂ)
  (t : H → ℂ) (T : ∀ i, Matrix H (A i) ℂ)

/-- Coefficients of products of local functionals after expanding every
piece in the same families of columns. -/
def coefficients (p : ∀ i, A i) : ℂ :=
  ∑ j, s j * ∏ i, R i j (p i)

theorem expand_matrix [DecidableEq I] (x : ∀ i, A i → ℂ) :
    ∑ j, s j * ∏ i, (R i *ᵥ x i) j =
      ∑ p : ∀ i, A i, coefficients s R p * ∏ i, x i (p i) := by
  simp only [mulVec, dotProduct, Fintype.prod_sum, Finset.prod_mul_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [coefficients, Finset.sum_mul, mul_assoc]

theorem coefficients_iff :
    coefficients s R = coefficients t T ↔
      ∀ x : ∀ i, A i → ℂ,
        ∑ j, s j * ∏ i, (R i *ᵥ x i) j = ∑ k, t k * ∏ i, (T i *ᵥ x i) k := by
  classical
  constructor
  · intro h x
    rw [expand_matrix, expand_matrix, h]
  · intro h
    funext p
    simpa only [mulVec_single_one, coefficients, Matrix.col, transpose_apply] using
      h (fun i => Pi.single (p i) 1)

end Piece

open Langlands.Analysis GroupScheme SimultaneousTransfer Transfer.Archimedean
open GeometricTransfer GeometricTransfer.ArchIntegrals Stabilization.TwistedElliptic
open Global Centralizer GaloisH1 StableIndexCount OrbitalAverage
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean
attribute [local instance] Chart.ga Chart.ha Chart.ja Chart.gx Chart.hx Chart.jx
  Chart.gt Chart.ht Chart.jt Chart.vg Chart.vs Chart.wg Chart.ws Chart.gc Chart.gl Chart.jc Chart.jl

variable {I : Type w} [Fintype I] {K : I → Type v} [∀ i, RCLike (K i)]
  {Z : Type u} [Group Z] (P : ∀ i, Local Z (K i))
  {J H : Type*} [Fintype J] [Fintype H]
  (s : J → Piece.{v,w,z} (fun i => rationalPoints (P i).C.G))
  (t : H → Piece.{v,w,z} (fun i => rationalPoints (P i).C.J))

/-- The source and target pieces are compared using local families of
source fibres. The tail integrals enter only after summing over pieces. -/
structure PieceComparison where
  n : I → ℕ
  a : ∀ i, Fin (n i) → Fibre.{v,z} (rationalPoints (P i).C.G)
  R : ∀ i, Matrix J (Fin (n i)) ℂ
  T : ∀ i, Matrix H (Fin (n i)) ℂ
  source : ∀ i j (f : (P i).Src), (s j).value i f.val =
    (R i *ᵥ fun l => (a i l).eval f.val) j
  target : ∀ i, (P i).FibreMatrix (a i) (fun k => (t k).fibre i) (T i)
  balance : Piece.coefficients (fun j => (s j).scalar) R =
    Piece.coefficients (fun k => (t k).scalar) T

namespace PieceComparison
variable {P s t} (C : PieceComparison P s t)

def row (k : H) (i : I) : (P i).Sample → ℂ :=
  Sum.elim (fun f => (C.T i *ᵥ fun l => (C.a i l).eval f.val) k)
    (fun g => (t k).value i g.val)

theorem interpolates (k : H) (i : I) : Interpolates (P i).regular (C.row k i) :=
  C.target i k

theorem reexpand (f : ∀ i, (P i).Src) :
    ∑ j, (s j).scalar * ∏ i, (s j).value i (f i).val =
      ∑ k, (t k).scalar * ∏ i, C.row k i (.inl (f i)) := by
  simp only [C.source]
  exact (Piece.coefficients_iff _ _ _ _).mp C.balance
    (fun i l => (C.a i l).eval (f i).val)

end PieceComparison

namespace Coordinates
variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {D : TwistedInnerForm θ L}
  {A : EllipticEndoscopy L} {ha : EndoscopicAutomorphismStatement.{u}}
  {P : ∀ i, Local (positiveTwistedCentre θ) (K i)}
  {m : A.Measures D ha} (e : Coordinates P m)

/-- Each linked pair has product measure descriptions related by matrices
of local orbital comparisons. -/
def MatrixPieces : Prop :=
  ∀ (U : AdmissibleTriple D) (q : A.M.FPoints D), U.A.Links A D U.point q →
    ∀ r : A.OrbitalData D q, ∃ (j k : ℕ)
      (s : Fin j → Piece.{v,w,z} (fun i => rationalPoints (P i).C.G))
      (t : Fin k → Piece.{v,w,z} (fun i => rationalPoints (P i).C.J)),
      e.SpecialCover U s ∧ e.StableCover r t ∧ Nonempty (PieceComparison P s t)

theorem matrixPieces_of_orbitalPieces (h : e.OrbitalPieces.{u,v,w,z}) :
    e.MatrixPieces.{u,v,w,z} := by
  intro U q link r
  obtain ⟨n, s, t, hs, ht, he, hb⟩ := h U q link r
  refine ⟨n, n, s, t, hs, ht, ⟨{
    n := fun _ => n
    a := fun i j => (s j).fibre i
    R := fun _ => 1
    T := fun _ => 1
    source := ?_
    target := ?_
    balance := ?_ }⟩⟩
  · intro i j f
    rw [one_mulVec]
    rfl
  · intro i k
    simp only [one_mulVec]
    exact hb k i
  · simp_rw [he]

set_option maxHeartbeats 900000 in
theorem localExpansion_of_matrixPieces (h : e.MatrixPieces)
    (ho : SpecialOrbitalStatement.{u}) (hk : KappaOrbitalStatement.{u})
    (hG : IsConnectedReductive G) (hθ : IsQuasiSemisimple θ 1) (hr : SplitRegular θ)
    (hf : ∀ f, IsTest hG (e.source f)) (hg : ∀ g, A.TestFunction D (e.target g)) :
    e.LocalExpansion := by
  intro U q link r
  obtain ⟨j, k, s, t, hs, ht, ⟨C⟩⟩ := h U q link r
  refine ⟨k, fun l => (t l).scalar, C.row, C.interpolates, fun f => ?_, fun g => ?_⟩
  · refine (e.special_expansion hs f ?_).trans (C.reexpand f)
    exact ((ho hG D U.pair.base.P U.pair.base.special hθ hr U.pair.base.dx
      U.pair.base.normalized).2 U.pair.character _ (hf f)).1
  · exact e.stable_expansion ht g (r.good hk (hg g))

set_option maxHeartbeats 1200000 in
theorem weighted_of_matrixPieces (h : e.MatrixPieces) (H : Inputs.{u})
    (hG : IsConnectedReductive G) (hθ : IsQuasiSemisimple θ 1) (hr : SplitRegular θ)
    (hf : IsTest hG e.f₀) (hg : A.TestFunction D e.g₀) : e.Weighted := by
  intro x U q link r
  obtain ⟨j, k, s, t, hs, ht, ⟨C⟩⟩ := h U q link r
  let f : Sources P := fun i => Central.pull (P i).C.V ((P i).z x) (P i).C.f
  let g : Targets P := fun i => translatedAux (P i).C.S (P i).C.W ((P i).w x) (P i).C.g
  have hfx : e.source f = translate x e.f₀ := e.source_pull x
  have hgx : e.target g = shift A D (m.n x) e.g₀ := e.target_shift x
  have h₁ := good_translate H hG hθ hr U.pair hf x
  have h₂ := good_shift H r hg (m.n x)
  rw [← hfx] at h₁
  rw [← hgx] at h₂
  have hv (l : Fin k) (i : I) : (t l).value i (g i).val =
      ((P i).a x : ℂ) * C.row l i (.inl (f i)) :=
    (C.target i).scale_eq (f i) (g i) _ (fun R => (P i).target_eq R x) l
  rw [← hfx, ← hgx, e.special_expansion hs f h₁, e.stable_expansion ht g h₂,
    C.reexpand, multiplier_val, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [hv, Finset.prod_mul_distrib]
  exact mul_left_comm _ _ _

theorem averaged_of_matrixPieces (h : e.MatrixPieces) (H : Inputs.{u})
    {hG : IsConnectedReductive G} (hθ : IsQuasiSemisimple θ 1) (hr : SplitRegular θ)
    (M : EllipticMeasures hG θ) (hf : IsTest hG e.f₀) (hg : A.TestFunction D e.g₀)
    (hc : multiplier (fun i => (P i).a) = 1) :
    m.AveragedMatching M e.g₀ e.f₀ :=
  averaged H hθ hr M m hf hg
    ((e.weighted_of_matrixPieces h H hG hθ hr hf hg).matchesTranslates hc)

end Coordinates
end Langlands.Endoscopy.TransferFactor.ArchCentral
