import Langlands.Stabilization.Geometric.UnipotentRadicalSupport
import Langlands.Stabilization.Geometric.UnipotentWeakApproximationProof
import Langlands.Stabilization.Geometric.UnipotentRadicalProductProof
import Langlands.Stabilization.Geometric.UnipotentInductionRowProof

/-! # Obtaining the measured induction matrix from open radical intersections -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r t

namespace Langlands.Stabilization.Geometric

open Descent

variable {F : Type u} [Field F] [NumberField F] {M G : GlobalKGroup F}

/-- Localization of a rational image equals the image of the principal tuple. -/
theorem GlobalKGroup.coefficientImage_diagonal (G : GlobalKGroup F) (V : Finset (Place F))
    (i : G.Index) {U : GroupScheme (Spec (CommRingCat.of F))} (j : U ⟶ (G.component i).G)
    (y : rationalPoints U) :
    G.coefficientImage V i j (fun v => GaloisPoint.extend F (AtPlace F v.val) U
      (GaloisPointComparison.rationalCoeffEquiv F U y)) =
      G.rationalAt V i (rationalPoints.map j y) := by
  funext v
  let K := AtPlace F v.val
  let C := (G.component i).G
  let a := CommAlgCat.ofHom (Algebra.ofId F K)
  apply congrArg (rationalPoints.map ((G.localization v.val).component i).iso.hom)
  apply congrArg (GaloisPointComparison.baseChangeCoeffEquiv F K C).symm
  change U.affinePointsTarget j _ (GaloisPoint.extend F K U _) =
    GaloisPoint.extend F K C (GaloisPointComparison.rationalCoeffEquiv F C (rationalPoints.map j y))
  rw [GaloisPointComparison.rationalCoeffEquiv_map]
  exact (DFunLike.congr_fun (U.affinePointsTarget_naturality j a)
    (GaloisPointComparison.rationalCoeffEquiv F U y)).symm

/-- The open intersection gives a point over the ground field in the specified
component, unipotent in every algebraic representation. -/
theorem GlobalLeviEmbedding.HasOpenRadicalIntersection.exists_unipotent
    {m : GlobalLeviEmbedding M G} {V : Finset (Place F)} {i : M.Index}
    {x : (M.component i).points} {c : Set (G.Points V)}
    (hc : m.HasOpenRadicalIntersection V i x c) (hx : (M.component i).Unipotent x) :
    ∃ g : (G.component (m.index i)).points, (G.component (m.index i)).Unipotent g ∧
      (⟨G.indices V (m.index i), G.rationalAt V (m.index i) g⟩ : G.Points V) ∈ c := by
  obtain ⟨P, U, p, l, j, _, hl, he, hj, h⟩ := hc
  let : IsAffineHom P.X.hom := hl.isAffineHom
  let : IsClosedImmersion j.hom.hom.left := hj.1.isClosedSubgroup
  let : IsAffineHom U.X.hom := by
    have ha : IsAffineHom (j.hom.hom.left ≫ P.X.hom) := inferInstance
    simpa only [Over.w] using ha
  let : IsAffine U.X.left := isAffine_of_isAffineHom U.X.hom
  let : Smooth U.X.hom := hj.1.smooth
  let (v : ↥V) : TopologicalSpace (U.affinePoints (CommAlgCat.of F (AtPlace F v.val))) :=
    U.affinePointsTopologicalSpace (CommAlgCat.of F (AtPlace F v.val))
  have hd := unipotentWeakApproximation F V U hj.1.connectedSpace hj.1.isUnipotent
  obtain ⟨y, hy⟩ := hd.exists_mem_open isOpen_interior h
  have hm := interior_subset hy
  have hu := unipotentRadicalProduct (D := G.component (m.index i)) (C := M.component i)
    l j p hj.1.isUnipotent hj.1.isNormal x hx y
  rw [he] at hu
  refine ⟨_, hu, ?_⟩
  rw [map_mul, ← G.coefficientImage_diagonal V (m.index i) (j ≫ p) y]
  exact hm

private theorem elliptic_of_rational_point {A : CoefficientCase.{u,v,w,r} F}
    (K : ∀ i, Levels (A.G.component i).G) (hK : ∀ i, HyperspecialOutside A.V (K i))
    {c : A.ζ.OrbitalClass A.V} {i : A.G.Index} (g : (A.G.component i).points)
    (hu : (A.G.component i).Unipotent g)
    (hg : (⟨A.G.indices A.V i, A.G.rationalAt A.V i g⟩ : A.G.Points A.V) ∈ c.val) :
    A.D.orbital c ∈ A.D.Γell := by
  let b := RationalOrbit.ofUnipotent A.ζ A.T.arch i g hu (fun v => A.G.unipotentAt i g hu v.val)
    (A.G.boundedOutside_of_unipotent A.T.arch i g hu)
  have hb : b.orbitalClass = c := Subtype.ext (A.Z.orbit_eq_of_point (c := c) hg)
  rw [← hb]
  exact (unipotentClass A.D K hK b (b.mem_Γunip_of_one A.D rfl)).2.1

theorem unipotentRadicalSupport : UnipotentRadicalSupportStatement.{u,v,w,r,t} := by
  intro F _ _
  refine ⟨fun _ _ _ _ hx _ hc => hc.exists_unipotent hx, ?_⟩
  intro A K hK I H Q hopen
  have hs (y : H) (e : A.D.Γ) (he : e ∈ A.D.Γunip)
      (hn : I.resΓ e (I.M.D.orbital (Q.rep y).orbitalClass) ≠ 0) : e ∈ A.D.Γell := by
    obtain ⟨c, rfl, hc⟩ := hopen y e he hn
    have hx : (I.M.G.component (Q.rep y).i).Unipotent ((Q.rep y).s⁻¹ * (Q.rep y).x) := by
      obtain ⟨u, hu, _, h⟩ := (Q.rep y).jordan.2
      rwa [h, inv_mul_cancel_left]
    obtain ⟨g, hu, hg⟩ := hc.exists_unipotent hx
    exact elliptic_of_rational_point (A := A) K hK g hu hg
  refine ⟨hs, ?_⟩
  intro hI B _ P E hE a b
  rw [((unipotentInductionRow (A := A) K hK P E hE).2 I hI).2 Q b]
  constructor
  · exact fun h => funext fun y => funext (h.2 y)
  · rintro rfl
    refine ⟨?_, fun _ _ => rfl⟩
    intro y e he hne
    exact not_ne_iff.mp fun h => hne (hs y e he h)

end Langlands.Stabilization.Geometric
