import Langlands.Endoscopy.GeometricTransfer.ArchRowCovariance
import Langlands.Endoscopy.GeometricTransfer.KGeometricIndex
import Langlands.Endoscopy.GeometricTransfer.KSourceGrading
import Langlands.Endoscopy.GeometricTransfer.KLeviDescent

/-! # Conjugate source columns and elliptic detection on real K-spaces -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000
namespace Langlands.Endoscopy.GeometricTransfer
open SimultaneousTransfer Transfer.Archimedean IdentityComponent RealCusp
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean
open private model_conj from Langlands.Endoscopy.GeometricTransfer.KGeometricIndex

/-- The rational component count is unchanged by rational conjugation. -/
theorem componentIndex_conj {k : Type*} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    {α : G ≅ G} {p q : rationalPoints G} (m : RegularModel α p) (n : RegularModel α q)
    {g : rationalPoints G} (h : (rationalTwist α).conj g p = q) :
    componentIndex (neutralPoints n.i) ((rationalTwist α).centralizer q) =
      componentIndex (neutralPoints m.i) ((rationalTwist α).centralizer p) := by
  obtain ⟨_, _, ⟨e⟩⟩ := schemeCentralizer G α p m.Z m.i m.represents
  obtain ⟨_, _, ⟨f⟩⟩ := schemeCentralizer G α q n.Z n.i n.represents
  obtain ⟨u⟩ := model_conj m n g h
  unfold componentIndex
  rw [Nat.card_congr e, Nat.card_congr f]
  exact Nat.card_congr (rationalComponentEquiv u.symm).toEquiv

variable {K : MW.KSpace} {C : KOrbital.Data K}
namespace KOrbital
open KDiagram

def columnCharacter (C : Data K) (i : K.family.Index) :
    rationalPoints (K.family.component i).G →* ℂˣ :=
  letI := (C i).affine
  letI := (C i).finiteType
  (C i).D.ω

/-- Rational transport in a single component, with compatible full centralizer
measures and the scalar in the right conjugation convention. -/
inductive Conjugate (C : Data K) : Column K → Column K → ℂˣ → Prop where
  | mk (i : K.family.Index) (p q : Regular (K.θ i)) (g : rationalPoints (K.family.component i).G)
      (h : (rationalTwist (K.θ i)).conj g p.val = q.val)
      (ht : letI := (C i).affine
            letI := (C i).finiteType
            (C i).D.Transport p q g) :
      Conjugate C ⟨i, p⟩ ⟨i, q⟩ (columnCharacter C i g)⁻¹

theorem Conjugate.eval {p q : Column K} {b : ℂˣ} (h : Conjugate C p q b) (x : I C) :
    (invariant C).tests.eval q x = (b : ℂ) * (invariant C).tests.eval p x := by
  cases h with
  | mk i p q g h ht =>
    let _ := (C i).affine
    let _ := (C i).affineHom
    let _ := (C i).finiteType
    let _ := (C i).norm
    let _ := (C i).normedSpace
    let _ := (C i).charts
    obtain ⟨f, rfl⟩ := (invariant C).proj_surjective x
    have hr : targetRoot q = targetRoot p := by
      unfold targetRoot
      rw [← h, ArchIntegrals.moving_conj]
    have he : ArchIntegrals.index (C i).D (C i).M q = ArchIntegrals.index (C i).D (C i).M p :=
      componentIndex_conj ((C i).M.model p) ((C i).M.model q) h
    rw [eval_proj, eval_proj, hr, he, ArchIntegrals.full_conj (C i).D (C i).V p q g h ht,
      mul_left_comm]
    rfl

end KOrbital

namespace KDiagram
open KOrbital
universe t
variable {Z : KDiagram C} {m : Z.diagram.Rows} (D : Z.SourceRows)
  (X : Coordinates.{0,0,0,t} Z.diagram m)

/-- Elliptic coordinates, rows seen in proper Levis, and the columns on
which the twisting character forces every evaluation to vanish. -/
def SourceRows.visible : Set (Column K) := {q | ¬allowed C q ∨ q ∈ D.fromLevis Set.univ ∨
  ∃ p : X.P, ∃ b, Conjugate C (X.orbit p) q b}

variable {D X}

theorem sourceDetect (hc : ClosedZeros C) (hd : DenseColumns C (D.visible X))
    (x : I C) (hx : x ∈ Z.diagram.cuspidal)
    (hz : ∀ p, (KOrbital.invariant C).tests.eval (X.orbit p) x = 0) : x = 0 := by
  apply KOrbital.eq_of_dense C hc hd
  intro q hq
  rw [map_zero]
  rcases hq with h | h | ⟨p, b, h⟩
  · exact eval_zero C h x
  · exact SourceRows.fromLevis_zero (fun p _ => (Z.mem_cuspidal x).mp hx p) q h
  · rw [h.eval x, hz p, mul_zero]

theorem sourceTransport (h : ∀ p, Conjugate C (X.orbit (X.rep (X.loc p)))
    (X.orbit p) (X.weight p)) (x : I C) (p : X.P) :
    (KOrbital.invariant C).tests.eval (X.orbit p) x =
      (X.weight p : ℂ) * X.column x (X.loc p).1 (X.loc p).2 := (h p).eval x

end KDiagram
end Langlands.Endoscopy.GeometricTransfer
