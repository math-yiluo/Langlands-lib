import Langlands.Endoscopy.Weighted.JordanConjugate
import Langlands.Endoscopy.Weighted.DiagramIntegralWeylProof
import Langlands.Endoscopy.Weighted.DiagramCompactTorusProof
import Langlands.Endoscopy.Weighted.PinnedDiagramCases

/-! # Integral torsion support under a change of endoscopic group -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.Unramified
open GroupScheme GaloisPointComparison CharZeroLocalField
attribute [local instance] diagramTopology
set_option maxHeartbeats 1400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe o
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {D D' : DiagramReference F} {Z : DiagramCentralCocycle D} {Z' : DiagramCentralCocycle D'}
  {x : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {x' : D'.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}

local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

/-- A compact Jordan decomposition admitting a rational conjugate whose
prime-to-residue-characteristic part is integral over the unramified extension. -/
def IntegralSupport (Z : DiagramCentralCocycle D) (x : D.H.affinePoints 𝔸) : Prop :=
  ∃ (Q : DiagramJordan D x) (y : D.H.affinePoints 𝔸),
    Z.RationalH (MulAut.conj y x) ∧ MulAut.conj y Q.ε ∈ unramifiedUnit D.N

namespace IntegralSupport

theorem compact (h : IntegralSupport Z x) : IsCompactElement x := h.choose.compact

variable {X : Type o} {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {Q : DiagramJordan D x}

theorem of_representative (R : IntegralRepresentative O Q) : IntegralSupport Z x :=
  ⟨Q, R.y, R.rational, by rw [← R.second]; exact R.unit⟩

/-- One successful test supplies the integral representative for every
Jordan decomposition of the point and every regular matching fibre. -/
theorem representative (h : IntegralSupport Z x) (hr : Z.RationalH x)
    (T : RegularDiagramFibre O x) (hp : D.HasPinning) (J : DiagramJordan D x) :
    Nonempty (IntegralRepresentative O J) := by
  obtain ⟨I, y, hy, he⟩ := h
  have hε := ((diagramJordan Z x hr I.compact I.centralizer).2 I J).2
  rw [hε] at he
  exact ⟨y, J.conjugate T hr y hy, rfl, rfl, hy, he,
    T.locus_conj y diagramRemoval diagramExistence diagramGeometricClass hp
      hp.fixedRegularDirection hr hy⟩

/-- Agreement of the rationality equations at one point identifies the
two central multipliers after projection. -/
theorem rational_image (f : D'.H ⟶ D.H) (hr' : Z'.RationalH x')
    (hr : Z.RationalH (D'.H.affinePointsTarget f 𝔸 x'))
    {y : D'.H.affinePoints 𝔸} (hy : Z'.RationalH y) :
    Z.RationalH (D'.H.affinePointsTarget f 𝔸 y) := by
  intro σ
  have h := hr σ
  rw [← DiagramCompactTorusProof.affinePointsTarget_smul, hr' σ, map_mul] at h
  rw [← DiagramCompactTorusProof.affinePointsTarget_smul, hy σ, map_mul, mul_right_cancel h]

/-- Integral support descends along an integral homomorphism of the
endoscopic groups at a pair of compatible rational points. -/
theorem project (h : IntegralSupport Z' x') (f : D'.H ⟶ D.H) (φ : D'.N.Hom D.N f)
    (hx : D'.H.affinePointsTarget f 𝔸 x' = x) (hr' : Z'.RationalH x') (hr : Z.RationalH x)
    (hc : IsMulCommutative (Subgroup.centralizer ({x} : Set _))) : IntegralSupport Z x := by
  subst x
  obtain ⟨I, y, hy, he⟩ := h
  have : IsAffineHom D.H.X.hom := D.redH.isAffineHom
  have : IsAffine D.H.X.left := isAffine_of_isAffineHom D.H.X.hom
  let := LocalGalois.Separable.sepClosureNormedField F
  have : T2Space (D.H.affinePoints 𝔸) := D.H.affinePointsT2Space 𝔸
  let π := D'.H.affinePointsTarget f 𝔸
  have hπ : Continuous π := D'.H.continuous_affinePointsTarget 𝔸 f
  have hu : IsTopUnipotent (residueChar F) (π I.unipotent) := by
    simpa only [IsTopUnipotent, Function.comp_def, map_pow, map_one] using (hπ.tendsto 1).comp I.top
  have ht : DiagramTorsion (residueChar F) (π I.ε) := by
    obtain ⟨n, hn, hp, hn'⟩ := I.torsion
    exact ⟨n, hn, hp, by rw [← map_pow, hn', map_one]⟩
  have hg (σ : SeparableClosure F ≃ₐ[F] SeparableClosure F) : σ • π I.unipotent = π I.unipotent := by
    rw [← DiagramCompactTorusProof.affinePointsTarget_smul, I.rational σ]
  let J : DiagramJordan D (π x') :=
    ⟨π I.unipotent, π I.ε, (congrArg π I.product).trans (map_mul π _ _), I.commute.map π,
      compactElement_image π hπ I.compact, hc, hg, hu, ht⟩
  refine ⟨J, π y, ?_, ?_⟩
  · simpa only [π, MulAut.conj_apply, map_mul, map_inv] using rational_image f hr' hr hy
  · simpa only [J, π, MulAut.conj_apply, map_mul, map_inv] using
      DiagramIntegralWeylProof.affinePointsTarget_mem_unramifiedUnit φ he

end IntegralSupport
end Langlands.Endoscopy.Weighted.Unramified
