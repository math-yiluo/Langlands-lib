import Langlands.Endoscopy.Weighted.DiagramMatchingParameter
import Langlands.Endoscopy.Weighted.DiagramGeometricClassProof
import Langlands.Endoscopy.Weighted.DiagramTorusComponentsProof
import Langlands.Endoscopy.Weighted.DiagramCompactTorusProof
import Langlands.Endoscopy.Weighted.DiagramExponentialProductProof
import Langlands.Endoscopy.Weighted.DiagramUnramifiedParameterProof
import Langlands.Endoscopy.Weighted.DiagramGeometricExpProof
import Langlands.Endoscopy.Weighted.DiagramRemovalProof
import Langlands.Endoscopy.Weighted.DiagramExistenceProof

/-! # The stable Lie parameter and the rational diagram locus: proof -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel TensorProduct

namespace Langlands.Endoscopy.Weighted

open GroupScheme GaloisPointComparison DiagramReferenceCoordinates DiagramUnramifiedCharts
open scoped GeometricLie

universe v

namespace DiagramMatchingParameterProof

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}

local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F Ω
local notation "Γ" => Ω ≃ₐ[F] Ω

section Galois

variable (O : DiagramOrigin Z B)

theorem smul_left (σ : Γ) (g : D.G.affinePoints 𝔸) :
    letI := O.galois
    σ • B.left g (B.left O.x O.δ) = B.left (σ • g) (B.left O.x O.δ) := by
  show B.chart _ (σ • (B.chart _).symm (B.chart _ g)) = B.chart _ (σ • g)
  rw [Equiv.symm_apply_apply]

theorem left_smul (σ : Γ) (r : D.G.affinePoints 𝔸) (x : X) :
    letI := O.galois
    σ • B.left r x = B.left (σ • r) (σ • x) := by
  obtain ⟨g, rfl⟩ := (B.left_bijective (B.left O.x O.δ)).surjective x
  dsimp only
  rw [← B.mul_left, smul_left, smul_left, smul_mul', B.mul_left]

theorem right_eq_left (p : X) (r : D.G.affinePoints 𝔸) : B.right p r = B.left (B.ad p r) p :=
  ((B.chart p).apply_symm_apply (B.right p r)).symm

theorem smul_ad (σ : Γ) (r : D.G.affinePoints 𝔸) :
    σ • B.ad (B.left O.x O.δ) r = B.ad (B.left O.x O.δ) (σ • r) := by
  have h (s : D.G.affinePoints 𝔸) : B.ad (B.left O.x O.δ) s =
      D.G.affinePointsTarget O.originAut.asIso.hom 𝔸 s :=
    DFunLike.congr_fun O.originAction s
  rw [h, h]
  change GaloisPoint.conjugate F Ω D.G σ _ =
    D.G.affinePointsTarget _ _ (GaloisPoint.conjugate F Ω D.G σ r)
  simp only [affinePointsTarget_apply, GaloisPoint.conjugate, affinePointMap_apply,
    Category.assoc]

theorem right_left (g r : D.G.affinePoints 𝔸) :
    B.right (B.left g (B.left O.x O.δ)) r =
      B.left (g * B.ad (B.left O.x O.δ) r) (B.left O.x O.δ) := by
  rw [B.commute, right_eq_left (B.left O.x O.δ) r, B.mul_left g]

theorem right_smul (σ : Γ) (x : X) (r : D.G.affinePoints 𝔸) :
    letI := O.galois
    σ • B.right x r = B.right (σ • x) (σ • r) := by
  obtain ⟨g, rfl⟩ := (B.left_bijective (B.left O.x O.δ)).surjective x
  rw [right_left, smul_left, smul_left, right_left, smul_mul', smul_ad]

/-- The chart through the rational integral origin. -/
theorem smul_eq_iff (σ : Γ) (g : D.G.affinePoints 𝔸) :
    letI := O.galois
    σ • B.left g (B.left O.x O.δ) = B.left g (B.left O.x O.δ) ↔ σ • g = g := by
  rw [smul_left]
  exact (B.left_bijective (B.left O.x O.δ)).injective.eq_iff

theorem fixed_iff_rational (x : X) :
    letI := O.galois
    (∀ σ : Γ, σ • x = x) ↔ Z.Rational ((B.chart O.δ).symm x) := by
  obtain ⟨g, rfl⟩ := (B.left_bijective (B.left O.x O.δ)).surjective x
  dsimp only
  have hc : (B.chart O.δ).symm (B.left g (B.left O.x O.δ)) = g * O.x := by
    rw [← B.mul_left]
    exact (B.chart O.δ).symm_apply_apply (g * O.x)
  rw [hc]
  refine forall_congr' fun σ => ?_
  rw [smul_eq_iff, smul_mul', O.rational σ]
  have hz := Subgroup.mem_center_iff.mp (Z.center σ) (σ • g)
  rw [← mul_assoc, hz, mul_assoc, mul_left_cancel_iff, mul_right_cancel_iff]

theorem mem_range_twistRationalMap (g : D.G.affinePoints 𝔸) :
    g ∈ (twistRationalMap F D.G).range ↔ ∀ σ : Γ, σ • g = g := by
  have : IsAffineHom D.G.X.hom := D.redG.isAffineHom
  have : IsAffine D.G.X.left := isAffine_of_isAffineHom D.G.X.hom
  refine Iff.trans ?_ (GaloisPoint.mem_range_extend_iff_algebraic F Ω D.G g)
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨rationalCoeffEquiv F D.G x, rfl⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := (rationalCoeffEquiv F D.G).surjective x
    exact ⟨y, rfl⟩

theorem fixed_iff_coset (x : X) :
    letI := O.galois
    (∀ σ : Γ, σ • x = x) ↔
      x ∈ twistedCoset B (twistRationalMap F D.G).range (B.left O.x O.δ) := by
  obtain ⟨g, rfl⟩ := (B.left_bijective (B.left O.x O.δ)).surjective x
  dsimp only
  simp only [smul_eq_iff]
  constructor
  · intro h
    exact ⟨g, (mem_range_twistRationalMap g).mpr h, rfl⟩
  · rintro ⟨g', hg', he⟩
    obtain rfl := (B.left_bijective (B.left O.x O.δ)).injective he
    exact (mem_range_twistRationalMap g').mp hg'

theorem smul_origin {ε : D.H.affinePoints 𝔸} (Q : DiagramUnramified O ε) (σ : Γ) :
    letI := O.galois
    σ • Q.point.twist.origin = Q.point.twist.origin := by
  rw [Q.point.origin, ← B.one_left (B.left O.x O.δ), smul_left, smul_one]

theorem smul_base {ε : D.H.affinePoints 𝔸} (Q : DiagramUnramified O ε) (σ : Γ) :
    letI := O.galois
    σ • Q.point.twist.base = Q.point.twist.base := by
  have h := Q.point.twist.rational
  rw [Q.point.origin, ← fixed_iff_coset O] at h
  exact h σ

end Galois

end DiagramMatchingParameterProof

set_option maxHeartbeats 1000000 in
open DiagramMatchingParameterProof DiagramUnramifiedAlignment in
/-- The reduction of `DiagramMatchingParameterStatement` to the statements
it combines. -/
theorem diagramMatchingParameter_of
    (hct : DiagramCompactTorusStatement.{v})
    (hep : DiagramExponentialProductStatement.{v})
    (hup : DiagramUnramifiedParameterStatement.{v})
    (hge : DiagramGeometricExpStatement.{0})
    (hrm : DiagramRemovalStatement.{0, v})
    (hex : DiagramExistenceStatement.{v}) :
    DiagramMatchingParameterStatement.{v} := by
  intro F _ _ _ _ _ D Z X K Δ 𝕂 B O
  refine ⟨left_smul O, right_smul O, fixed_iff_rational O, fixed_iff_coset O, ?_⟩
  intro gamma J Q m a h b g p n L C P U I S A R hbound hpin hdir htoral hrat hqs hreg hcomm
  refine ⟨smul_origin O Q, smul_base O Q, ?_⟩
  let _ := O.galois
  obtain ⟨T⟩ := hct hbound Q gamma J.unipotent htoral hrat J.centralizer J.product J.commute
    J.rational J.top
  obtain ⟨pr⟩ := hep A R gamma J.unipotent J.product T
  obtain ⟨-, -, -, -, -, -, hY⟩ := hup A R hqs
  have hrep : A.Represents R pr.Y pr.x pr.y := ⟨pr.r, pr.represents⟩
  have hregp : RegularProduct (L := L) R pr.x pr.y pr.c :=
    ⟨hreg.1, hreg.2 pr.c _ pr.product, pr.characters⟩
  obtain ⟨-, ⟨q, hq, hqu⟩, hdesc⟩ := (hY pr.Y pr.x pr.y).2 hrep pr.c hregp
  have hft : LocallyOfFiniteType D.G.X.hom := by
    have := D.redG.smooth
    infer_instance
  have : IsAffineHom D.G.X.hom := D.redG.isAffineHom
  obtain ⟨⟨E⟩, -, -⟩ := hge D.G hft
  have hE := (E.graph _ _).mp pr.exponential
  let a₁ := affinePointsTarget Q.torus.W.toGrp Q.torus.w 𝕂 pr.a₀
  have hs : affinePointsTarget Q.pair.S.toGrp Q.pair.s 𝕂 a₁ =
      affinePointsTarget Q.torus.W.toGrp (Q.torus.w ≫ Q.pair.s) 𝕂 pr.a₀ :=
    (DiagramGeometricClassProof.affinePointsTarget_comp _ _ _).symm
  have hcomm₀ := hcomm _ pr.matching
  rw [← hs] at hcomm₀
  obtain ⟨-, hall⟩ := diagramTorusComponents.{0, v, 0} hpin Q
  have h1 := hall a₁ hcomm₀
  have hI := h1.2.1
  have htp := h1.2.2.2.1
  have hst0 := h1.2.2.2.2 (V := Additive (lieKernel D.G (SeparableClosure F))) E.exp E.domain _
    hE.1 (hE.2.trans hs.symm) E.injective
  have hst1 := fun g : D.G.affinePoints 𝕂 => E.stable g _ hE.1
  have hst2 := fun g : D.G.affinePoints 𝕂 => E.conjugate g _ hE.1
  have hst := (hst0 hst1 hst2).1
  obtain ⟨-, hgc⟩ := diagramGeometricClass O gamma J.centralizer
  have hπ : affinePointsTarget Q.pair.S.toGrp Q.pair.π 𝕂 a₁ * Q.pair.e = pr.c := by
    rw [← DiagramGeometricClassProof.affinePointsTarget_comp]
    exact pr.projection
  obtain ⟨-, hclass⟩ := hgc Q pr.c _ pr.product
  obtain ⟨-, hlocus⟩ := hclass a₁ hπ
  refine ⟨{
    product := pr
    q := q
    parameter := hq
    unique := hqu
    descent := hdesc q hq
    E := E
    Z₀ := targetVector (L := L) R pr.x pr.y
    vector := rfl
    domain := hE.1
    value := hE.2
    neutral := hE.2 ▸ pr.centralizer
    stable := (hdesc q hq).2.1
    centralizer := by rw [hE.2, ← hs]; exact hI
    stabilizer := hst
    torus := by rw [hst, hE.2, ← hs]; exact htp
    locus := ?_ }⟩
  rw [hE.2, ← hs, ← hlocus]
  ext δ
  constructor
  · rintro ⟨P', hP⟩
    exact ⟨(fixed_iff_rational O δ).mpr hP.2.1, (hrm O gamma).1 P' δ hP⟩
  · rintro ⟨hfix, hgp⟩
    exact ((hex hpin hdir O gamma hrat J.centralizer).1 δ ((fixed_iff_rational O δ).mp hfix)
      (hcomm δ hgp)).mp hgp

/-- The stable Lie parameter of a diagram and the description of its rational
diagram locus: `DiagramMatchingParameterStatement`, obtained from the reduction
`diagramMatchingParameter_of` and the proofs of the compact torus, exponential
product, unramified parameter, geometric exponential, removal and existence
statements. -/
theorem diagramMatchingParameter : DiagramMatchingParameterStatement.{v} :=
  diagramMatchingParameter_of diagramCompactTorusStatement diagramExponentialProduct
    diagramUnramifiedParameter diagramGeometricExp diagramRemoval diagramExistence

end Langlands.Endoscopy.Weighted
