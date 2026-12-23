import Langlands.Endoscopy.Weighted.DiagramOrientation

/-! # Root and coroot evaluations on opposite embeddings -/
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

variable {q} {Ω : Type} [Field Ω] [Algebra F Ω]
namespace Outside

variable {M N : Type*} [CommGroup M] [CommGroup N]

/-- Extend an evaluation by inversion on the opposite copy. -/
def extend (f : R.Place Ω → M →* N) (k : q.Outside Ω) : M →* N :=
  if k.2.2.val then (f (place k))⁻¹ else f (place k)

theorem extend_opp (f : R.Place Ω → M →* N)
    (hf : ∀ (i : R.Index) (h : R.Symmetric i) (j : R.rootField i →ₐ[F] Ω) t,
      f ⟨i, j.comp h.reverses.involution.toAlgHom⟩ t = (f ⟨i,j⟩ t)⁻¹)
    (k : q.Outside Ω) (t : M) : extend f (opp k) t = (extend f k t)⁻¹ := by
  by_cases h : R.Symmetric k.1.val
  · rw [opp_sym k h]
    simp only [extend, place, k.2.2.property h, Bool.false_eq_true, ite_false]
    exact hf _ h _ _
  · rw [opp_asym k h]
    cases hc : k.2.2.val <;> simp [extend, place, hc]

def units (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω] : Gal(Ω/F) →* MulAut Ωˣ where
  toFun σ := Units.mapEquiv σ.toMulEquiv
  map_one' := MulEquiv.ext fun _ => rfl
  map_mul' _ _ := MulEquiv.ext fun _ => rfl

end Outside

variable {U V : Type*} [CommGroup U] [CommGroup V]
  (X : TorusComplex Gal(Ω/F) U V)

/-- Values of the norm roots before restriction to the support or to positive signs. -/
structure NormRoots (R : DiagramRootChart C K S) where
  eval : R.Place Ω → V →* Ωˣ
  neg : ∀ (i : R.Index) (h : R.Symmetric i) (j : R.rootField i →ₐ[F] Ω) v,
    eval ⟨i, j.comp h.reverses.involution.toAlgHom⟩ v = (eval ⟨i,j⟩ v)⁻¹
  conjugate : ∀ (σ : Gal(Ω/F)) (k : R.Place Ω) v,
    eval ⟨k.1, σ.toAlgHom.comp k.2⟩ (X.act₁ σ v) = Units.map σ.toMonoidHom (eval k v)
  kills : ∀ k u, eval k (X.d u) = 1

variable (q) {X} [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [FiniteDimensional F K] [IsSepClosure F Ω] [Algebra K Ω] [IsScalarTower F K Ω]
  {W U' V' : Type*} [Group W] [TopologicalSpace W]
  [CommGroup U'] [CommGroup V'] {Y : TorusComplex W U' V'}
  {p : W →* Gal(Ω/F)} {reg : ∀ f : Gal(Ω/F) → U, IsLocallyConstant f → X.regular f}
  {Q : TorusComplex.Pairing X Y} {hp : DenseRange p} {z : (W → U') × V'}
  (b : R.CorootSystem hp reg Q q.s z)

/-- Evaluate on the given embedding before selecting its positive sign. -/
def rawCoroot (k : R.Place Ω) : Ωˣ →* U :=
  if h : R.Symmetric k.1 then (b.symmetric k.1 h).r.eval k.2
  else (b.asymmetric k.1 h).eval k.2

theorem rawCoroot_neg (i : R.Index) (h : R.Symmetric i) (j : R.rootField i →ₐ[F] Ω) (t : Ωˣ) :
    q.rawCoroot b ⟨i, j.comp h.reverses.involution.toAlgHom⟩ t = (q.rawCoroot b ⟨i,j⟩ t)⁻¹ := by
  simp only [rawCoroot, dite_eq_left h]
  exact (b.symmetric i h).r.neg j t

theorem rawCoroot_killed (k : R.Place Ω) (t : Ωˣ) : X.d (q.rawCoroot b k t) = 1 := by
  unfold rawCoroot
  split
  · rename_i h
    exact (b.symmetric k.1 h).r.fixed k.2 t
  · rename_i h
    exact (b.asymmetric k.1 h).fixed k.2 t

theorem rawCoroot_act (σ : Gal(Ω/F)) (k : R.Place Ω) (t : Ωˣ) :
    X.act₀ σ (q.rawCoroot b k t) =
      q.rawCoroot b ⟨k.1, σ.toAlgHom.comp k.2⟩ (Outside.units F Ω σ t) := by
  by_cases h : R.Symmetric k.1
  · simp only [rawCoroot, dite_eq_left h]
    exact ((b.symmetric k.1 h).r.conjugate σ k.2 t).symm
  · simp only [rawCoroot, dite_eq_right h]
    exact ((b.asymmetric k.1 h).conjugate σ k.2 t).symm

variable (n : R.Index → ℤ) (r : NormRoots X R)

/-- Use the integral multiplicity on the coroot side. -/
def evaluation : (q.orientation b).Evaluation (Outside.units F Ω) X where
  coroot k := Outside.extend (q.rawCoroot b) k ^ n k.1.val
  root := Outside.extend r.eval
  killed k t := by
    simp only [MonoidHom.zpow_apply, map_zpow, Outside.extend]
    split <;> simp [q.rawCoroot_killed b]
  kills k u := by unfold Outside.extend; split <;> simp [r.kills]
  neg₀ k t := by
    change (Outside.extend _ (Outside.opp k) ^ n (Outside.opp k).1.val) t = _
    have hk : (Outside.opp k).1 = k.1 := by unfold Outside.opp; split <;> rfl
    rw [hk, MonoidHom.zpow_apply, MonoidHom.zpow_apply,
      Outside.extend_opp _ (q.rawCoroot_neg b), inv_zpow]
  neg₁ := Outside.extend_opp _ r.neg
  act₀ σ k t := by
    change X.act₀ σ _ = (Outside.extend _ (Outside.move σ k) ^ n k.1.val) _
    unfold Outside.move
    simp only [MonoidHom.zpow_apply, map_zpow, Outside.extend, Outside.place]
    split <;> simp only [MonoidHom.inv_apply, map_inv, q.rawCoroot_act b]
  act₁ σ k v := by
    change Outside.extend r.eval (Outside.move σ k) _ = _
    unfold Outside.move
    simp only [Outside.extend, Outside.place]
    split
    · rw [MonoidHom.inv_apply, MonoidHom.inv_apply, map_inv]
      exact congrArg Inv.inv (r.conjugate σ (Outside.place k) v)
    · exact r.conjugate σ (Outside.place k) v

theorem positive_coroot (k : (q.orientation b).pos) (t : Ωˣ) :
    (q.evaluation b n r).coroot k.val t =
      b.coroot (Outside.place k.val) t ^ n k.val.1.val := by
  have hk : q.positiveOutside b k.val := k.property
  simp only [evaluation, MonoidHom.zpow_apply, Outside.extend, Outside.place, rawCoroot,
    DiagramRootChart.CorootSystem.coroot]
  by_cases h : R.Symmetric k.val.1.val
  · simp [h, k.val.2.2.property h]
  · simp only [positiveOutside, dite_eq_right h] at hk
    simp only [dite_eq_right h, ← hk]
    cases k.val.2.2.val <;> simp

end DiagramTransferRoots
end Langlands.Endoscopy.Weighted
