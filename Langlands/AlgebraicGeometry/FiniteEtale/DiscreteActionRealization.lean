import Langlands.AlgebraicGeometry.FiniteEtale.GeometricContinuousActionEquivalenceProof
import Langlands.GroupScheme.Descent.CoproductTestDatum
import Mathlib.Topology.Algebra.MulAction

/-! # Realizing a discrete monodromy action by finite étale covers -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped FintypeCatDiscrete

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.AlgebraicGeometry.FiniteEtale

open GroupScheme.Descent

variable {S : Scheme.{u}} {Ω : Type u} [Field Ω]
  (s : Spec (.of Ω) ⟶ S) (hs : ∀ Y : Cover S, Finite (Fiber s Y))
  (X : Type u) [MulAction (FundamentalGroup s hs) X]

/-- Finite étale covers whose disjoint union of fibres at the reference point
realizes the supplied action of the automorphism group of the fibre functor. -/
structure DiscreteActionRealization where
  Index : Type u
  coverAt : Index → Cover S
  fiberEquiv : (Σ j, Fiber s (coverAt j)) ≃ X
  fiberEquiv_smul (g : FundamentalGroup s hs) (j : Index) (x : Fiber s (coverAt j)) :
    fiberEquiv ⟨j, g • x⟩ = g • fiberEquiv ⟨j, x⟩

local notation "Γ" => FundamentalGroup s hs
local notation "Orbits" => MulAction.orbitRel.Quotient Γ X

open MulAction.orbitRel.Quotient in
private def sigmaOrbitsEquiv : (Σ q : Orbits, q.orbit) ≃ X := by
  refine Equiv.ofBijective (fun q => q.2.val) ⟨?_, ?_⟩
  · rintro ⟨q, x, hx⟩ ⟨r, y, hy⟩ hxy
    change x = y at hxy
    subst y
    have hqr : q = r := (mem_orbit.mp hx).symm.trans (mem_orbit.mp hy)
    subst r
    rfl
  · intro x
    exact ⟨⟨Quotient.mk'' x, ⟨x, mem_orbit.mpr rfl⟩⟩, rfl⟩

private def orbitContAction
    (hopen : ∀ x : X, IsOpen (MulAction.stabilizer Γ x : Set Γ)) (q : Orbits) :
    ContAction FintypeCat.{u} Γ := by
  let : TopologicalSpace X := ⊥
  let : DiscreteTopology X := ⟨rfl⟩
  let : ContinuousSMul Γ X := continuousSMul_iff_stabilizer_isOpen.mpr hopen
  have hfinite : q.orbit.Finite := by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    change (MulAction.orbit Γ x).Finite
    exact (isCompact_range (continuous_id.smul (continuous_const (y := x)))).finite_of_discrete
  letI : Fintype q.orbit := hfinite.fintype
  let : TopologicalSpace q.orbit := ⊥
  let : DiscreteTopology q.orbit := ⟨rfl⟩
  refine ⟨Action.FintypeCat.ofMulAction Γ (FintypeCat.of q.orbit), ?_⟩
  change ContinuousSMul Γ q.orbit
  apply continuousSMul_iff_stabilizer_isOpen.mpr
  intro x
  have he : (MulAction.stabilizer Γ x : Set Γ) = (MulAction.stabilizer Γ x.val : Set Γ) := by
    ext g
    exact Subtype.ext_iff
  exact he.symm ▸ hopen x.val

namespace DiscreteActionRealization

variable [ConnectedSpace S] [IsLocallyNoetherian S] [IsAlgClosed Ω] in
/-- Realize each orbit independently by the geometric finite étale action
equivalence. Open stabilizers and compactness of the fundamental group give
finiteness of each orbit. -/
def ofOpenStabilizers (hopen : ∀ x : X, IsOpen (MulAction.stabilizer Γ x : Set Γ)) :
    DiscreteActionRealization s hs X := by
  let : (continuousActionFunctor s hs).IsEquivalence := geometricContinuousActionEquivalence s hs
  let F := continuousActionFunctor s hs
  let B := orbitContAction s hs X hopen
  let Y (q : Orbits) := F.objPreimage (B q)
  let e (q : Orbits) := F.objObjPreimageIso (B q)
  let E (q : Orbits) : Fiber s (Y q) ≃ q.orbit := FintypeCat.equivEquivIso.symm
    ((forget₂ (ContAction FintypeCat Γ) FintypeCat).mapIso (e q))
  refine ⟨Orbits, Y, (Equiv.sigmaCongrRight E).trans (sigmaOrbitsEquiv s hs X), ?_⟩
  intro g j x
  change (E j (g • x)).val = g • (E j x).val
  have hc : E j (g • x) = g • E j x := ConcreteCategory.congr_hom ((e j).hom.hom.comm g) x
  exact congrArg Subtype.val hc

variable {s hs X} (R : DiscreteActionRealization s hs X)

local notation "pieces" => fun j : R.Index => (R.coverAt j).obj.left

/-- The scheme over the base obtained by taking the disjoint union of the
realizing covers. -/
def over : Over S := Over.mk (Sigma.desc (fun j => (R.coverAt j).obj.hom))

private def factorHom {T : Scheme.{u}} (b : T ⟶ S) (f : Over.mk b ⟶ R.over)
    (c : CoproductFactor pieces f.left) : Σ j, Over.mk b ⟶ (R.coverAt j).obj :=
  ⟨c.index, Over.homMk c.map (by
    change c.map ≫ (R.coverAt c.index).obj.hom = b
    calc
      _ = (c.map ≫ Sigma.ι pieces c.index) ≫ R.over.hom := by
        rw [Category.assoc]
        exact congrArg (c.map ≫ ·) (Sigma.ι_comp_desc (fun j => (R.coverAt j).obj.hom) c.index).symm
      _ = f.left ≫ R.over.hom := congrArg (· ≫ R.over.hom) c.fac
      _ = b := Over.w f)⟩

/-- Include a map to a summand as a map to the realizing scheme over the base. -/
def joinHom {T : Scheme.{u}} {b : T ⟶ S} (j : R.Index) (f : Over.mk b ⟶ (R.coverAt j).obj) :
    Over.mk b ⟶ R.over :=
  Over.homMk (f.left ≫ Sigma.ι pieces j) (by
    rw [Category.assoc]
    exact (congrArg (f.left ≫ ·) (Sigma.ι_comp_desc (fun j => (R.coverAt j).obj.hom) j)).trans (Over.w f))

/-- Over a connected test a map to the realizing scheme lies in exactly one
of its finite étale summands. -/
def homSumEquiv {T : Scheme.{u}} [ConnectedSpace T] (b : T ⟶ S) :
    (Over.mk b ⟶ R.over) ≃ Σ j, Over.mk b ⟶ (R.coverAt j).obj where
  toFun f := factorHom R b f (CoproductFactor.ofConnected (T := T) f.left)
  invFun q := R.joinHom q.1 q.2
  left_inv f := Over.OverMorphism.ext (CoproductFactor.ofConnected (T := T) f.left).fac
  right_inv := by
    rintro ⟨j, f⟩
    let c : CoproductFactor pieces (R.joinHom j f).left := ⟨j, f.left, rfl⟩
    have hc : CoproductFactor.ofConnected (T := T) (R.joinHom j f).left = c := Subsingleton.elim _ _
    exact (congrArg (factorHom R b (R.joinHom j f)) hc).trans (by
      apply Sigma.ext
      · rfl
      · exact heq_of_eq (Over.OverMorphism.ext rfl))

/-- Evaluate a field-valued point of the realizing scheme in the original
action, using a supplied isomorphism from the fibre functor at the reference
point to the fibre functor at that point. -/
def pointEquiv {Ω' : Type u} [Field Ω'] {t : Spec (.of Ω') ⟶ S}
    {ht : ∀ Y : Cover S, Finite (Fiber t Y)} (p : fiberFunctor s hs ≅ fiberFunctor t ht) :
    (Over.mk t ⟶ R.over) ≃ X := by
  let : ConnectedSpace (Spec (.of Ω')) := inferInstanceAs (ConnectedSpace (PrimeSpectrum Ω'))
  exact (R.homSumEquiv t).trans ((Equiv.sigmaCongrRight fun j =>
    (FintypeCat.equivEquivIso.symm (p.app (R.coverAt j))).symm).trans R.fiberEquiv)

/-- On a chosen finite étale summand the evaluation uses that summand's fibre
and the inverse of the supplied isomorphism of fibre functors. -/
theorem pointEquiv_joinHom {Ω' : Type u} [Field Ω'] {t : Spec (.of Ω') ⟶ S}
    {ht : ∀ Y : Cover S, Finite (Fiber t Y)} (p : fiberFunctor s hs ≅ fiberFunctor t ht)
    (j : R.Index) (x : Fiber t (R.coverAt j)) :
    R.pointEquiv p (R.joinHom j x) = R.fiberEquiv ⟨j, p.inv.app (R.coverAt j) x⟩ := by
  let : ConnectedSpace (Spec (.of Ω')) := inferInstanceAs (ConnectedSpace (PrimeSpectrum Ω'))
  change R.fiberEquiv ((Equiv.sigmaCongrRight fun j =>
    (FintypeCat.equivEquivIso.symm (p.app (R.coverAt j))).symm)
    (R.homSumEquiv t ((R.homSumEquiv t).symm ⟨j, x⟩))) = _
  rw [Equiv.apply_symm_apply]
  rfl

end DiscreteActionRealization

end Langlands.AlgebraicGeometry.FiniteEtale
