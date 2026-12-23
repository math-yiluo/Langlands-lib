import Langlands.Endoscopy.SimultaneousTransfer.PrimeSeparation
import Langlands.Endoscopy.SimultaneousTransfer.CycleVariation
import Langlands.Endoscopy.SimultaneousTransfer.WeilDual

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme GaloisPointComparison LocalDuality Principal Weighted StableRepresentatives
open scoped PointInstances

universe u w
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
local notation "K" => AlgebraicClosure F

namespace RegularModel.EnclosingTorus
open private RegularModel.encode from Langlands.Endoscopy.SimultaneousTransfer.RowCohomology
open private EnclosingTorus.coboundary from
  Langlands.Endoscopy.SimultaneousTransfer.TorusConjugators
variable {G : GroupScheme (Spec (CommRingCat.of F))} {α : G ≅ G} {p q : rationalPoints G}
  {m : RegularModel α p} (E : m.EnclosingTorus)
local notation "bc" => GroupScheme.baseChange (baseMap F (AlgebraicClosure F))
local notation "up" => rationalExtend F K G
local notation "C" => baseChangeCoeffEquiv F K
local notation "TK" => rationalPoints (baseChanged F K E.T.toGrp)
local notation "L" => rationalPoints.map (CategoryTheory.Functor.map (bc) E.t)
local notation "Zc" => TwistedConjugacy.Cocycle (GaloisSide F) (affinePoints m.full.toGrp (CommAlgCat.of F K))
local notation "jK" => affinePointsTarget m.full.toGrp (CommGroupScheme.groupHom E.j) (CommAlgCat.of F K)

/-- The cocycle of a torus conjugator, computed inside the enclosing torus. -/
def Transporter (q : rationalPoints G) (c : Zc) : Prop :=
  IsLocallyConstant c.val ∧ ∃ t : TK, (twistK α).conj (L t) (up p) = up q ∧
    ∀ σ, jK (c.val σ) = C E.T.toGrp t * σ • (C E.T.toGrp t)⁻¹

variable {E}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem exists_transporter [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (h : q ∈ E.orbit) : ∃ c, E.Transporter q c := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨z, hz, he⟩ := exists_cocycle α m.represents ht
  let c : Zc := ⟨fun σ => C m.Z (z σ), fun σ τ => by
    dsimp only
    rw [hz.1 σ τ, map_mul, baseChangeCoeffEquiv_rationalConjugate]; rfl⟩
  refine ⟨c, ?_, t, ht, (EnclosingTorus.coboundary E t c).mp ?_⟩
  · apply (continuousFiniteRecovery F K m.Z c).1.mpr
    simpa only [c, MulEquiv.symm_apply_apply] using hz
  · simpa only [c, MulEquiv.symm_apply_apply] using he

variable {c d : TwistedConjugacy.Cocycle (GaloisSide F)
  (affinePoints m.full.toGrp (CommAlgCat.of F (AlgebraicClosure F)))}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
theorem Transporter.represents (h : E.Transporter q c) :
    ∃ a : m.ClassKernel, m.RepresentsClass q a ∧ lcClass c h.1 = a.val := by
  obtain ⟨t, ht, he⟩ := h.2
  have hc := (EnclosingTorus.coboundary E t c).mpr he
  refine ⟨⟨lcClass c h.1, ?_⟩, ⟨L t, c, ht, rfl, hc⟩, rfl⟩
  symm
  apply Quotient.sound
  refine ⟨(C G (L t))⁻¹, fun σ => ?_⟩
  change m.Z.affinePointsTarget m.i (CommAlgCat.of F K) (c.val σ) =
    (C G (L t))⁻¹⁻¹ * 1 * σ • (C G (L t))⁻¹
  rw [inv_inv, mul_one]
  exact (RegularModel.encode m (L t) c).mp hc σ

omit [CharZero F] in
theorem Transporter.pair_eq (h : E.Transporter q c) (h' : E.Transporter q d)
    (D : DualChange m.full) : D.P.pair (D.j.push c) D.z = D.P.pair (D.j.push d) D.z := by
  obtain ⟨a, ha, hc⟩ := h.represents
  obtain ⟨b, hb, hd⟩ := h'.represents
  have hab := ha.unique hb
  rw [← D.j.character_class D.P D.cycle c h.1, ← D.j.character_class D.P D.cycle d h'.1,
    hc, hd, hab]

end RegularModel.EnclosingTorus

namespace DualChange
variable {T : CommGroupScheme (Spec (CommRingCat.of F))} {D : DualChange T}

theorem projects_point (hT : IsTorus T.toGrp) {Q : WeilProjection T D.Y}
    (h : Q.Adjoint hT D.j D.P) : D.Projects hT (Q.point hT D.cycle) :=
  ⟨torusWeilAction T, fun b => (weil_fixed_iff T hT b).mp, Q.q, Q.equivariant, Q.killed, h, rfl⟩

end DualChange

namespace LocalFamily
variable {Z : LocalFamily.{u,w} F} {p : Regular Z.X.α}
local notation "m" => Z.X.D.model p
local notation "power" => (fun e : Z.X.G ≅ Z.X.G => e ≪≫ Z.X.α)

namespace RowSet
variable (U : Z.RowSet p) (E : (Z.X.D.model p).EnclosingTorus)

/-- Changes for all fixed points, using the contragredient Weil action. -/
def WeilChanges : Prop :=
  ∀ s : fixedDual (torusAction F K E.T), ∀ b ∈ U.rows, ∃ r ∈ U.rows, ∃ (D : DualChange E.T)
    (Q : WeilProjection E.T D.Y), Q.Adjoint E.maximal.1 D.j D.P ∧ Q.q D.z.2 = s.val ∧
      r.ChangesBy b D (torusH1Map F K E.j)

/-- A dual cycle which pairs nontrivially with a torus transporter can
be used to change every row in the collection. -/
def PrimeChanges (n : ℕ) : Prop :=
  ∀ q ∈ primePoints E n, ∃ (c : TwistedConjugacy.Cocycle (GaloisSide F)
      (affinePoints (m).full.toGrp (CommAlgCat.of F K))) (D : DualChange (m).full),
    E.Transporter q.val c ∧ D.P.pair (D.j.push c) D.z ≠ 1 ∧
    ∀ b ∈ U.rows, ∃ r ∈ U.rows, r.ChangesBy b D (MonoidHom.id _)

variable {U E} {n : ℕ}

theorem WeilChanges.tate (h : U.WeilChanges E) : U.TateChanges E := by
  intro s b hb
  obtain ⟨r, hr, D, Q, ha, hq, hc⟩ := h s b hb
  have he : Q.point E.maximal.1 D.cycle = s := Subtype.ext hq
  exact ⟨r, hr, D, he ▸ DualChange.projects_point E.maximal.1 ha, hc⟩

theorem PrimeChanges.separation (h : U.PrimeChanges E n) : U.PrimeSeparation E n := by
  intro q hq
  obtain ⟨c, D, hc, hD, hshift⟩ := h q hq
  obtain ⟨a, ha, he⟩ := hc.represents
  obtain ⟨t, ht, _⟩ := hc.2
  have hg := (geometricConjugate_iff Z.X.α p.val q.val).mpr ⟨_, ht⟩
  refine ⟨D.character.comp (MonoidHom.id _), fun b hb => ?_⟩
  obtain ⟨r, hr, hchange⟩ := hshift b hb
  have hs := hchange.byCharacter
  refine ⟨r, hr, hs, (hs q (b.geometric_mem hg) a ha).relative_ne_iff.mpr ?_⟩
  change D.j.character D.P D.cycle a.val ≠ 1
  rw [← he, D.j.character_class D.P D.cycle c hc.1]
  exact hD

end RowSet

theorem characters_of_cycles {n : ℕ} (hn : GeometricallyInner ((power)^[n] (Iso.refl _)))
    (h : ∀ p ∈ Z.essential, ∃ (E : (Z.X.D.model p).EnclosingTorus)
      (U : Z.RowSet p), U.WeilChanges E ∧ U.PrimeChanges E n) :
    ∀ p ∈ Z.essential, ∃ B : Z.CharacterRows.{u,w,w}, p.val ∈ Z.fiber (B.row 0) := by
  apply characters_of_prime hn
  intro p hp
  obtain ⟨E, U, hw, hd⟩ := h p hp
  exact ⟨E, U, hw.tate.torusShifts, hd.separation⟩

theorem characters_of_inner_cycles (hi : GeometricallyInner Z.X.α)
    (h : ∀ p ∈ Z.essential, ∃ (E : (Z.X.D.model p).EnclosingTorus)
      (U : Z.RowSet p), U.WeilChanges E) :
    ∀ p ∈ Z.essential, ∃ B : Z.CharacterRows.{u,w,w}, p.val ∈ Z.fiber (B.row 0) := by
  apply characters_of_inner hi
  intro p hp
  obtain ⟨E, U, hw⟩ := h p hp
  exact ⟨E, U, hw.tate.torusShifts⟩

end LocalFamily
end Langlands.Endoscopy.SimultaneousTransfer
