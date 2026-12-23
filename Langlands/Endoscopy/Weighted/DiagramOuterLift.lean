import Langlands.Endoscopy.Weighted.DiagramEvaluation

/-! # Semisimple lifts on the complementary set of embeddings -/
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
  (r : NormRoots X R) (ε : rationalPoints S.toGrp)

/-- The value of the norm character at the semisimple point, in every embedding. -/
def NormRoots.HasValues (r : NormRoots X R) (ε : rationalPoints S.toGrp) (v : V) : Prop :=
  ∀ k : R.Place Ω, (r.eval k v : Ω) = k.2 (R.value ε k.1)

/-- Restrict the root characters to the symmetric orbits used for the induced parameters. -/
def onSupport : q.RootMap X where
  root :=
    { toFun v i := ⟨coord.symm fun j => r.eval ⟨i.val,j⟩ v, by
        apply coord.injective
        funext j
        change r.eval ⟨i.val, j.comp (q.reversal i).toAlgHom⟩ v * r.eval ⟨i.val,j⟩ v = 1
        rw [r.neg _ (q.symm_of_support i), inv_mul_cancel]⟩
      map_one' := by
        funext i; apply Subtype.ext; apply coord.injective; funext j
        exact map_one (r.eval ⟨i.val,j⟩)
      map_mul' v w := by
        funext i; apply Subtype.ext; apply coord.injective; funext j
        exact map_mul (r.eval ⟨i.val,j⟩) v w }
  kills u := by
    funext i; apply Subtype.ext; apply coord.injective; funext j
    exact r.kills ⟨i.val,j⟩ u
  equivariant σ v := by
    funext i; apply Subtype.ext; apply coord.injective; funext j
    have h := r.conjugate σ ⟨i.val,σ.symm.toAlgHom.comp j⟩ v
    have he : σ.toAlgHom.comp (σ.symm.toAlgHom.comp j) = j :=
      AlgHom.ext fun y => σ.apply_symm_apply (j y)
    simp only [he] at h
    exact h

theorem onSupport_values (v : V) (h : r.HasValues ε v) :
    q.HasValues ε ((q.onSupport r).root v) := fun i j => h ⟨i.val,j⟩

/-- Use the ordinary or doubled residual formula even when the dual norm is trivial. -/
def auxFactor (i : R.Index) : RootFactor (R.rootField i) :=
  ⟨if (R.orbit i).Multipliable then .doubled else .ordinary, q.a i, q.χ i⟩

def normUnit (R : DiagramRootChart C K S) (ε : rationalPoints S.toGrp) (i : R.Index) :
    (R.rootField i)ˣ := Units.mk0 (R.value ε i) (by
  intro he
  have hm := R.value_eq ε i
  rw [he] at hm
  exact (R.point ε (R.orbit i).χ).toMul.ne_zero hm.symm)

variable [CharZero K]

def auxLift (i : R.Index) : (R.rootField i)ˣ :=
  (q.auxFactor i).residualLift (R.value ε i) (q.denominator ε i)

theorem auxLift_one (i : R.Index) (hv : R.value ε i = 1) :
    (q.auxLift ε i : R.rootField i) =
      if (R.orbit i).Multipliable then 2 else (q.denominator ε i).val / (q.a i).val := by
  rw [auxLift, hv, RootFactor.residualLift, Units.val_mk0, RootFactor.residual_at_one]
  by_cases hm : (R.orbit i).Multipliable <;> simp [auxFactor, hm]

theorem auxLift_neg_one (i : R.Index) (hv : R.value ε i = -1) :
    (q.auxLift ε i : R.rootField i) =
      if (R.orbit i).Multipliable then -(q.denominator ε i).val else -2 / (q.a i).val := by
  rw [auxLift, hv, RootFactor.residualLift, Units.val_mk0, RootFactor.residual_at_neg_one]
  by_cases hm : (R.orbit i).Multipliable <;> simp [auxFactor, hm]

/-- Signed denominators on all symmetric rows. -/
structure AllSigns : Prop where
  group : ∀ i (h : R.Symmetric i), h.signAut (q.a i) = -(q.a i : R.rootField i)
  lie : ∀ i (h : R.Symmetric i), h.signAut (q.denominator ε i) = -(q.denominator ε i : R.rootField i)

theorem AllSigns.restrict {q : DiagramTransferRoots R} {ε : rationalPoints S.toGrp}
    (hs : q.AllSigns ε) : q.Signs ε := ⟨fun i => hs.group i.val _, fun i => hs.lie i.val _⟩

theorem auxLift_quotient (hs : q.AllSigns ε) (i : R.Index) (h : R.Symmetric i) :
    q.auxLift ε i / Units.map h.reverses.involution.toMonoidHom (q.auxLift ε i) =
      normUnit R ε i := by
  have hk : (q.auxFactor i).kind = .ordinary ∨ (q.auxFactor i).kind = .doubled := by
    unfold auxFactor; split <;> simp
  apply Units.ext
  rw [Units.val_div_eq_div_val, div_eq_iff (Units.ne_zero _), mul_comm]
  exact ((q.auxFactor i).reversal_mul (R.value ε i) _ h.signAut (normUnit R ε i).ne_zero
    (h.reverses.involution_value ε) (hs.group i h) (hs.lie i h) hk).symm

/-- Values on the original embeddings and on their formal opposites. -/
def outerValue (k : q.Outside Ω) : Ωˣ :=
  Units.map k.2.1.toMonoidHom (if k.2.2.val then q.auxLift ε k.1.val / normUnit R ε k.1.val
    else q.auxLift ε k.1.val)

theorem outerValue_quotient (hs : q.AllSigns ε) (v : V) (hv : r.HasValues ε v)
    (k : q.Outside Ω) : q.outerValue ε k / q.outerValue ε (Outside.opp k) =
      Outside.extend r.eval k v := by
  have he : Units.map k.2.1.toMonoidHom (normUnit R ε k.1.val) = r.eval (Outside.place k) v :=
    Units.ext (hv (Outside.place k)).symm
  by_cases h : R.Symmetric k.1.val
  · rw [Outside.opp_sym k h]
    simp only [outerValue, Outside.extend, k.2.2.property h, Bool.false_eq_true, ite_false]
    rw [← he, ← q.auxLift_quotient ε hs _ h, map_div]
    rfl
  · rw [Outside.opp_asym k h]
    cases hc : k.2.2.val <;> simp [outerValue, Outside.extend, hc, div_eq_mul_inv] <;> exact he

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [FiniteDimensional F K] [IsSepClosure F Ω] [Algebra K Ω] [IsScalarTower F K Ω]
  {W U' V' : Type*} [Group W] [TopologicalSpace W]
  [CommGroup U'] [CommGroup V'] {Y : TorusComplex W U' V'}
  {p : W →* Gal(Ω/F)} {reg : ∀ f : Gal(Ω/F) → U, IsLocallyConstant f → X.regular f}
  {Q : TorusComplex.Pairing X Y} {hp : DenseRange p} {z : (W → U') × V'}
  (b : R.CorootSystem hp reg Q q.s z)

include b in
theorem auxLift_support (hz : Y.IsCycle z) (i : R.Index) (hi : i ∈ q.support) :
    q.auxLift ε i = q.lift ε i := by
  have he : q.auxFactor i = q.factor i := by
    by_cases hm : (R.orbit i).Multipliable <;>
      simp [auxFactor, factor, DiagramRootOrbit.kind, restrictedRootCase, q.dual_neg b hz i hi, hm]
  rw [auxLift, lift, he]

def outerLift (n : R.Index → ℤ) (hs : q.AllSigns ε) (v : V) (hv : r.HasValues ε v) :
    (q.evaluation b n r).Lift v where
  value := q.outerValue ε
  equivariant _ _ := rfl
  quotient := q.outerValue_quotient r ε hs v hv

end DiagramTransferRoots

namespace DiagramRootChart.NormCharacters
variable [CharZero K] (N : NormCharacters R) (e : ∀ i, N.Extension i)
  (s : D.Y →+ Additive ℂˣ) (ε : rationalPoints S.toGrp) (d : ∀ i, (R.rootField i)ˣ)

theorem allSigns_adapted (hs : ∀ i (h : R.Symmetric i), h.signAut (d i) = -(d i : R.rootField i)) :
    (N.adapted e s ε d).AllSigns ε where
  group i h := RestrictedRootCase.adjusted_sign ((R.orbit i).kind s) _ _ (hs i h)
  lie i h := by rw [denominator_adapted]; exact hs i h

end DiagramRootChart.NormCharacters
end Langlands.Endoscopy.Weighted
