import Langlands.Endoscopy.Weighted.TorsionAlignment
import Langlands.Endoscopy.Weighted.RegularDiagramFibre
import Langlands.Endoscopy.Weighted.DiagramDescent
import Langlands.Endoscopy.Weighted.DiagramJordan
import Langlands.GroupScheme.AffinePointTopologicalGroup

/-! # Simultaneous transport and the rational diagram locus -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology Filter
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.Unramified
open GroupScheme CharZeroLocalField

universe o
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {D : DiagramReference F} {Z : DiagramCentralCocycle D} {X : Type o}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {gamma : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}

local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)
local notation "Γ" => SeparableClosure F ≃ₐ[F] SeparableClosure F

local instance sepTopology (G : GroupScheme (Spec (CommRingCat.of F))) :
    TopologicalSpace (G.affinePoints (CommAlgCat.of F (SeparableClosure F))) :=
  letI : TopologicalSpace 𝔸 := LocalGalois.Separable.sepClosureTopology F
  G.affinePointsTopologicalSpace 𝔸

namespace RegularDiagramFibre

/-- Change only the endoscopic conjugating element in the reference fibre. -/
def conjugate (T : RegularDiagramFibre O gamma) (y : D.H.affinePoints 𝔸) :
    RegularDiagramFibre O (MulAut.conj y gamma) where
  a := T.a
  h := y * T.h
  target := by
    rw [map_mul, MulAut.mul_apply]
    exact congrArg (MulAut.conj y) T.target
  left := T.left
  right := T.right

theorem pair_conj (y : D.H.affinePoints 𝔸) (δ : X) :
    O.GeometricPair (MulAut.conj y gamma) δ ↔ O.GeometricPair gamma δ := by
  constructor
  · rintro ⟨a, g, h, hδ, hγ⟩
    refine ⟨a, g, y⁻¹ * h, hδ, ?_⟩
    rw [map_mul, MulAut.mul_apply, ← hγ, ← MulAut.mul_apply, ← map_mul, inv_mul_cancel,
      map_one, MulAut.one_apply]
  · rintro ⟨a, g, h, hδ, hγ⟩
    exact ⟨a, g, y * h, hδ, by rw [hγ, map_mul, MulAut.mul_apply]⟩

/-- On the regular fibre rational diagrams are preserved in both directions
when the new endoscopic point satisfies the same central Galois equation. -/
theorem locus_conj (T : RegularDiagramFibre O gamma) (y : D.H.affinePoints 𝔸)
    (hd : DiagramRemovalStatement.{0,o}) (he : DiagramExistenceStatement.{o})
    (hg : DiagramGeometricClassStatement.{0,o}) (hp : D.HasPinning)
    (hdir : HasFixedRegularDirection D.t D.α)
    (hr : Z.RationalH gamma) (hr' : Z.RationalH (MulAut.conj y gamma)) :
    O.diagramLocus (MulAut.conj y gamma) = O.diagramLocus gamma := by
  ext δ
  constructor
  · rintro ⟨P, h⟩
    exact T.joins he hg hp hdir hr h.2.1 ((pair_conj y δ).mp ((hd O _).1 P δ h))
  · rintro ⟨P, h⟩
    exact (T.conjugate y).joins he hg hp hdir hr' h.2.1 ((pair_conj y δ).mpr ((hd O _).1 P δ h))

end RegularDiagramFibre

/-- A simultaneous representative with integral torsion part and the very
same rational matching locus in the original twisted space. -/
structure IntegralRepresentative (O : DiagramOrigin Z B) (Q : DiagramJordan D gamma) where
  y : D.H.affinePoints 𝔸
  J : DiagramJordan D (MulAut.conj y gamma)
  first : J.unipotent = MulAut.conj y Q.unipotent
  second : J.ε = MulAut.conj y Q.ε
  rational : Z.RationalH (MulAut.conj y gamma)
  unit : J.ε ∈ unramifiedUnit D.N
  locus : O.diagramLocus (MulAut.conj y gamma) = O.diagramLocus gamma

/-- The torus correction transports both factors and preserves the matching locus. -/
theorem DiagramJordan.representative (Q : DiagramJordan D gamma) (T : RegularDiagramFibre O gamma)
    (hr : Z.RationalH gamma) (P : TorsionPosition D Q.ε)
    {C : Subgroup (D.H.affinePoints 𝔸)} (A : P.AdjointCoordinates C) (hu : Q.unipotent ∈ C)
    (hw : DiagramWeylLangStatement.{0}) (hd : DiagramRemovalStatement.{0,o})
    (he : DiagramExistenceStatement.{o}) (hg : DiagramGeometricClassStatement.{0,o})
    (hp : D.HasPinning) (hdir : HasFixedRegularDirection D.t D.α) :
    Nonempty (IntegralRepresentative O Q) := by
  obtain ⟨R⟩ := P.integral hw Q.torsion
  obtain ⟨y, hy, hf, heps⟩ := R.align_fixed A hu Q.rational
  have hr' : Z.RationalH (MulAut.conj y gamma) := by
    intro σ
    rw [Q.product, map_mul, smul_mul', hf, heps Z (Q.rational_part hr) σ,
      ← mul_assoc, Subgroup.mem_center_iff.mp (Z.centerH σ), mul_assoc]
  have : IsAffineHom D.H.X.hom := D.redH.isAffineHom
  have : IsAffine D.H.X.left := isAffine_of_isAffineHom D.H.X.hom
  let := LocalGalois.Separable.sepClosureNormedField F
  have : IsTopologicalGroup (D.H.affinePoints 𝔸) := D.H.affinePointsIsTopologicalGroup 𝔸
  have : T2Space (D.H.affinePoints 𝔸) := D.H.affinePointsT2Space 𝔸
  let f := MulAut.conj y
  have hc : Continuous f := (continuous_const.mul continuous_id).mul continuous_const
  have htop : IsTopUnipotent (residueChar F) (f Q.unipotent) := by
    simpa only [IsTopUnipotent, Function.comp_def, map_pow, map_one] using (hc.tendsto 1).comp Q.top
  have ht : DiagramTorsion (residueChar F) (f Q.ε) := by
    obtain ⟨n, hn, hp', hn'⟩ := Q.torsion
    exact ⟨n, hn, hp', by rw [← map_pow, hn', map_one]⟩
  let J : DiagramJordan D (MulAut.conj y gamma) :=
    ⟨f Q.unipotent, f Q.ε, (congrArg f Q.product).trans (map_mul f _ _), Q.commute.map f,
      compactElement_image f.toMonoidHom hc Q.compact, (T.conjugate y).endoscopic, hf, htop, ht⟩
  exact ⟨y, J, rfl, rfl, hr', hy, T.locus_conj y hd he hg hp hdir hr hr'⟩

end Langlands.Endoscopy.Weighted.Unramified
