import Langlands.Endoscopy.Weighted.RootOrientation
import Langlands.Endoscopy.Weighted.DiagramReduction

/-! # Opposite embeddings off the support of the induced root parameters -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical ValuativeRel
namespace Langlands.Endoscopy.Weighted
open GroupScheme GroupScheme.GaloisPointComparison Nonstandard Principal RootCharacter RootOrbitUnits

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {F K : Type} [Field F] [NormedField K] [Algebra F K]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {R : DiagramRootChart C K S}

namespace DiagramTransferRoots
variable (q : DiagramTransferRoots R)

/-- A symmetric orbit contains both signs. On an asymmetric orbit the
second copy of the embeddings represents the opposite orbit. -/
abbrev Outside (Ω : Type) [Field Ω] [Algebra F Ω] :=
  Σ i : {i : R.Index // i ∉ q.support}, (R.rootField i.val →ₐ[F] Ω) ×
    {c : Bool // R.Symmetric i.val → c = false}

variable {q} {Ω : Type} [Field Ω] [Algebra F Ω]
namespace Outside

abbrev place (k : q.Outside Ω) : R.Place Ω := ⟨k.1.val, k.2.1⟩

def move (σ : Gal(Ω/F)) (k : q.Outside Ω) : q.Outside Ω :=
  ⟨k.1, σ.toAlgHom.comp k.2.1, k.2.2⟩

@[simp] theorem move_one (k : q.Outside Ω) : move 1 k = k := rfl

theorem move_mul (σ τ : Gal(Ω/F)) (k : q.Outside Ω) : move (σ * τ) k = move σ (move τ k) := rfl

def action (q : DiagramTransferRoots R) (Ω : Type) [Field Ω] [Algebra F Ω] :
    Gal(Ω/F) →* Equiv.Perm (q.Outside Ω) where
  toFun σ :=
    { toFun := move σ
      invFun := move σ⁻¹
      left_inv := by intro k; rw [← move_mul, inv_mul_cancel, move_one]
      right_inv := by intro k; rw [← move_mul, mul_inv_cancel, move_one] }
  map_one' := Equiv.ext move_one
  map_mul' σ τ := Equiv.ext (move_mul σ τ)

def opp (k : q.Outside Ω) : q.Outside Ω :=
  if h : R.Symmetric k.1.val then ⟨k.1, k.2.1.comp h.reverses.involution.toAlgHom, k.2.2⟩
  else ⟨k.1, k.2.1, !k.2.2.val, fun hs => (h hs).elim⟩

theorem opp_sym (k : q.Outside Ω) (h : R.Symmetric k.1.val) :
    opp k = ⟨k.1, k.2.1.comp h.reverses.involution.toAlgHom, k.2.2⟩ := dite_eq_left h

theorem opp_asym (k : q.Outside Ω) (h : ¬R.Symmetric k.1.val) :
    opp k = ⟨k.1, k.2.1, !k.2.2.val, fun hs => (h hs).elim⟩ := dite_eq_right h

theorem twice : Function.Involutive (opp (q := q) (Ω := Ω)) := by
  rintro ⟨i, j, c⟩
  by_cases h : R.Symmetric i.val
  · have he : (j.comp h.reverses.involution.toAlgHom).comp h.reverses.involution.toAlgHom = j :=
      AlgHom.ext fun x => congrArg j (h.involutive x)
    rw [opp_sym (⟨i, j, c⟩ : q.Outside Ω) h, opp_sym _ h]
    exact congrArg (fun f => (⟨i, f, c⟩ : q.Outside Ω)) he
  · rw [opp_asym (⟨i, j, c⟩ : q.Outside Ω) h, opp_asym _ h]
    simp

theorem commute (σ : Gal(Ω/F)) (k : q.Outside Ω) : move σ (opp k) = opp (move σ k) := by
  by_cases h : R.Symmetric k.1.val
  · rw [opp_sym _ h, opp_sym (move σ k) h]; rfl
  · rw [opp_asym _ h, opp_asym (move σ k) h]; rfl

end Outside

variable (q) [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [FiniteDimensional F K] [IsSepClosure F Ω] [Algebra K Ω] [IsScalarTower F K Ω]
  {W U V U' V' : Type*} [Group W] [TopologicalSpace W] [CommGroup U] [CommGroup V]
  [CommGroup U'] [CommGroup V'] {X : TorusComplex Gal(Ω/F) U V} {Y : TorusComplex W U' V'}
  {p : W →* Gal(Ω/F)} {reg : ∀ f : Gal(Ω/F) → U, IsLocallyConstant f → X.regular f}
  {Q : TorusComplex.Pairing X Y} {hp : DenseRange p} {z : (W → U') × V'}
  (b : R.CorootSystem hp reg Q q.s z)

def positiveOutside (k : q.Outside Ω) : Prop :=
  if h : R.Symmetric k.1.val then k.2.1 ∈ (b.symmetric k.1.val h).g.pos
  else k.2.2.val = false ↔ k.2.1 ∈ b.positive k.1.val h

theorem positive_opp (k : q.Outside Ω) :
    q.positiveOutside b (Outside.opp k) ↔ ¬q.positiveOutside b k := by
  rcases k with ⟨i, j, c⟩
  by_cases h : R.Symmetric i.val
  · rw [Outside.opp_sym _ h]
    simp only [positiveOutside, dite_eq_left h]
    exact (b.symmetric i.val h).g.flip j
  · rw [Outside.opp_asym _ h]
    cases hc : c.val <;> simp [positiveOutside, h, hc]

def orientation : RootOrientation Gal(Ω/F) (q.Outside Ω) where
  act := Outside.action q Ω
  opp := Outside.opp
  twice := Outside.twice
  commute := Outside.commute
  pos := {k | q.positiveOutside b k}
  flip := q.positive_opp b

theorem outside_inverts (σ : Gal(Ω/F)) (k : (q.orientation b).pos) :
    (q.orientation b).signs.neg σ k = true ↔ b.Inverts σ (Outside.place k.val) := by
  rw [RootOrientation.neg]
  have hk : q.positiveOutside b k.val := k.property
  change ¬q.positiveOutside b (Outside.move σ⁻¹ k.val) ↔ _
  rcases k with ⟨⟨i,j,c⟩, _⟩
  unfold Outside.move
  by_cases h : R.Symmetric i.val
  · simp only [positiveOutside, dite_eq_left h] at hk
    simp only [positiveOutside, Outside.place, DiagramRootChart.CorootSystem.Inverts,
      dite_eq_left h, hk, true_and]
    rfl
  · cases hc : c.val <;>
      simp only [positiveOutside, Outside.place, DiagramRootChart.CorootSystem.Inverts,
        dite_eq_right h, hc, Bool.true_eq_false, true_iff, false_iff, not_not] at hk ⊢
    · rw [ite_eq_left hk]; rfl
    · rw [ite_eq_right hk]; rfl

end DiagramTransferRoots
end Langlands.Endoscopy.Weighted
