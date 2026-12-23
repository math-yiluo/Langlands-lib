import Langlands.Endoscopy.Weighted.DiagramFullProduct

/-! # Dual coordinates on the embeddings outside the support -/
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

variable {Ω : Type} [Field Ω] [Algebra F Ω]
variable {U V : Type*} [CommGroup U] [CommGroup V]
  {X : TorusComplex Gal(Ω/F) U V}
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [FiniteDimensional F K] [IsSepClosure F Ω] [Algebra K Ω] [IsScalarTower F K Ω]
  {W U' V' : Type*} [Group W] [TopologicalSpace W]
  [CommGroup U'] [CommGroup V'] [TopologicalSpace U'] {Y : TorusComplex W U' V'}
  {p : W →* Gal(Ω/F)} {reg : ∀ f : Gal(Ω/F) → U, IsLocallyConstant f → X.regular f}
  {Q : TorusComplex.Pairing X Y} {hp : DenseRange p} {z : (W → U') × V'}

/-- Dual cocharacters of the norm roots and the missing asymmetric evaluations
of the coroots on the dual torus. -/
structure DualNormRoots (p : W →* Gal(Ω/F)) (Y : TorusComplex W U' V') (z : (W → U') × V') where
  eval : R.Place Ω → ℂˣ →ₜ* U'
  neg : ∀ (i : R.Index) (h : R.Symmetric i) (j : R.rootField i →ₐ[F] Ω) t,
    eval ⟨i, j.comp h.reverses.involution.toAlgHom⟩ t = (eval ⟨i,j⟩ t)⁻¹
  act : ∀ (w : W) (k : R.Place Ω) t,
    eval ⟨k.1, (p w).toAlgHom.comp k.2⟩ t = Y.act₀ w (eval k t)
  killed : ∀ k t, Y.d (eval k t) = 1
  asym : ∀ i, ¬R.Symmetric i → (R.rootField i →ₐ[F] Ω) → V' →* ℂˣ
  conjugate : ∀ (w : W) i h j v, asym i h j (Y.act₁ w v) = asym i h (RootParameter.back p w j) v
  kills : ∀ i h j t, asym i h j (Y.d t) = 1
  dual : ∀ i h, asym i h (base F (R.rootField i) Ω) z.2 = (R.orbit i).dualNorm q.s

variable (b : R.CorootSystem hp reg Q q.s z) (n : R.Index → ℤ) (u : q.DualNormRoots p Y z)

def supportedDual : q.DualRoots p Y := fun i =>
  { eval j := u.eval ⟨i.val,j⟩
    neg j := u.neg i.val (q.symm_of_support i) j
    equivariant w j := u.act w ⟨i.val,j⟩
    killed j := u.killed ⟨i.val,j⟩ }

def rawDual (k : R.Place Ω) : V' →* ℂˣ :=
  if h : R.Symmetric k.1 then (b.symmetric k.1 h).d.eval k.2 else u.asym k.1 h k.2

theorem rawDual_neg (i : R.Index) (h : R.Symmetric i) (j : R.rootField i →ₐ[F] Ω) (v : V') :
    q.rawDual b u ⟨i, j.comp h.reverses.involution.toAlgHom⟩ v = (q.rawDual b u ⟨i,j⟩ v)⁻¹ := by
  simp only [rawDual, dite_eq_left h]
  exact (b.symmetric i h).d.neg j v

theorem rawDual_kills (k : R.Place Ω) (t : U') : q.rawDual b u k (Y.d t) = 1 := by
  unfold rawDual
  split
  · rename_i h; exact (b.symmetric k.1 h).d.killed k.2 t
  · rename_i h; exact u.kills k.1 h k.2 t

theorem rawDual_back (w : W) (k : R.Place Ω) (v : V') :
    q.rawDual b u k (Y.act₁ w v) = q.rawDual b u ⟨k.1, RootParameter.back p w k.2⟩ v := by
  by_cases h : R.Symmetric k.1
  · simp only [rawDual, dite_eq_left h]
    exact (b.symmetric k.1 h).d.equivariant w k.2 v
  · simp only [rawDual, dite_eq_right h]
    exact u.conjugate w k.1 h k.2 v

theorem rawDual_act (w : W) (k : R.Place Ω) (v : V') :
    q.rawDual b u ⟨k.1, (p w).toAlgHom.comp k.2⟩ (Y.act₁ w v) = q.rawDual b u k v := by
  have he : RootParameter.back p w ((p w).toAlgHom.comp k.2) = k.2 :=
    AlgHom.ext fun x => (p w).symm_apply_apply (k.2 x)
  simp only [q.rawDual_back b u, he]

theorem rawDual_value (hz : Y.IsCycle z) (k : R.Place Ω) :
    q.rawDual b u k z.2 = (R.orbit k.1).dualNorm q.s := by
  obtain ⟨w, hw⟩ := RootParameter.exists_back hp k.2 (base F (R.rootField k.1) Ω)
  have he := q.rawDual_kills b u k (z.1 w)
  rw [hz.2.2, map_mul, map_inv, inv_mul_eq_one, q.rawDual_back b u, hw] at he
  rw [he]
  by_cases h : R.Symmetric k.1
  · simp only [rawDual, dite_eq_left h]; exact b.dual k.1 h
  · simp only [rawDual, dite_eq_right h]; exact u.dual k.1 h

def weilOrientation : RootOrientation W (q.Outside Ω) where
  act := (q.orientation b).act.comp p
  opp := Outside.opp
  twice := Outside.twice
  commute w := Outside.commute (p w)
  pos := (q.orientation b).pos
  flip := q.positive_opp b

omit [TopologicalSpace U'] in
theorem weil_inverts (w : W) (k : (q.weilOrientation b).pos) :
    (q.weilOrientation b).signs.neg w k = true ↔ b.Inverts (p w) (Outside.place k.val) := by
  erw [RootOrientation.neg, ← q.outside_inverts b (p w) k, RootOrientation.neg]
  simp only [weilOrientation, MonoidHom.comp_apply, map_inv]

/-- Both off-diagonal terms use the inverse evaluation on the dual side. -/
def dualEvaluation : (q.weilOrientation b).Evaluation (1 : W →* MulAut ℂˣ) Y where
  coroot k := (Outside.extend (fun j => (u.eval j).toMonoidHom) k)⁻¹
  root k := (Outside.extend (q.rawDual b u) k ^ n k.1.val)⁻¹
  killed k t := by
    unfold Outside.extend
    split <;> simp [u.killed]
  kills k t := by
    unfold Outside.extend
    split <;> simp [q.rawDual_kills b u]
  neg₀ k t := by
    exact congrArg Inv.inv (Outside.extend_opp (fun j => (u.eval j).toMonoidHom) u.neg k t)
  neg₁ k v := by
    have hk : (Outside.opp k).1 = k.1 := by unfold Outside.opp; split <;> rfl
    change ((Outside.extend _ (Outside.opp k) ^ n (Outside.opp k).1.val)⁻¹) v = _
    simp only [hk, MonoidHom.inv_apply, MonoidHom.zpow_apply,
      Outside.extend_opp _ (q.rawDual_neg b u), inv_zpow]
  act₀ w k t := by
    change Y.act₀ w _ = (Outside.extend (fun j => (u.eval j).toMonoidHom) (Outside.move (p w) k))⁻¹ t
    unfold Outside.move
    simp only [Outside.extend, Outside.place, MonoidHom.inv_apply, map_inv]
    split
    · rw [MonoidHom.inv_apply, MonoidHom.inv_apply, map_inv]
      exact congrArg Inv.inv (congrArg Inv.inv (u.act w (Outside.place k) t).symm)
    · exact congrArg Inv.inv (u.act w (Outside.place k) t).symm
  act₁ w k v := by
    change ((Outside.extend _ (Outside.move (p w) k) ^ n k.1.val)⁻¹) (Y.act₁ w v) =
      ((Outside.extend _ k ^ n k.1.val)⁻¹) v
    unfold Outside.move
    simp only [Outside.extend, Outside.place, MonoidHom.inv_apply, MonoidHom.zpow_apply]
    split <;> simp only [MonoidHom.inv_apply, q.rawDual_act b u w (Outside.place k)]

def outerDualValue (k : q.Outside Ω) : ℂˣ :=
  if k.2.2.val then (R.orbit k.1.val).dualNorm q.s ^ n k.1.val else 1

/-- The dual lift equals one on the symmetric rows off the support. -/
def outerDualLift (hz : Y.IsCycle z) : (q.dualEvaluation b n u).Lift z.2 where
  value := q.outerDualValue n
  equivariant _ _ := rfl
  quotient k := by
    change q.outerDualValue n k / q.outerDualValue n (Outside.opp k) =
      ((Outside.extend (q.rawDual b u) k ^ n k.1.val)⁻¹) z.2
    have he := q.rawDual_value b u hz (Outside.place k)
    by_cases h : R.Symmetric k.1.val
    · have h1 : (R.orbit k.1.val).dualNorm q.s = 1 :=
        Classical.byContradiction fun hn => k.1.property ((q.mem_support _).mpr ⟨h, hn⟩)
      rw [Outside.opp_sym k h]
      simp [outerDualValue, Outside.extend, k.2.2.property h, he, h1]
    · rw [Outside.opp_asym k h]
      cases hc : k.2.2.val <;> simp [outerDualValue, Outside.extend, hc, he]

end DiagramTransferRoots
end Langlands.Endoscopy.Weighted
