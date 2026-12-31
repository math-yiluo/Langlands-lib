import Langlands.Stabilization.Geometric.AddedProductPairs

/-! # Weyl transport of the bounded classes of Levi subgroups -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

namespace Langlands.Stabilization.Geometric.CoefficientCase.StableLevel

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{0,0,0,0} F} {p : A.ζ.Part A.V} {S : Finset (Place F)}
    {R : StableLevel A p S} {Y : R.LeviLists}

abbrev boundedAt (R : StableLevel A p S) (i : WithTop R.L.Index) : Type :=
  (R.L.groupAt i).Z.unramifiedClasses (R.L.groupAt i).V S

def boundedValue (R : StableLevel A p S) (t : Σ i, R.boundedAt i) : ℂ :=
  R.orbitalAt t.1 t.2

namespace LeviLists.Original

/-- Use the original Weyl group on the disjoint union of the class sets.
The orbital normalization is tested on generators. -/
structure OrbitalAction (D : Y.Original) where
  move : D.W →* Equiv.Perm (Σ i, R.boundedAt i)
  projection : ∀ w t, (move w t).1 = w • t.1
  generators : Set D.W
  generates : Subgroup.closure generators = ⊤
  weight : ∀ w ∈ generators, ∀ t, R.boundedValue t = R.boundedValue (move w t)

namespace OrbitalAction

variable {D : Y.Original} (O : D.OrbitalAction)

theorem invariant (w : D.W) (t : Σ i, R.boundedAt i) :
    R.boundedValue t = R.boundedValue (O.move w t) := by
  have hw : w ∈ Subgroup.closure O.generators := by rw [O.generates]; exact Subgroup.mem_top _
  induction hw using Subgroup.closure_induction generalizing t with
  | mem w hw => exact O.weight w hw t
  | one => rw [map_one]; rfl
  | mul w u _ _ ihw ihu =>
    rw [map_mul,Equiv.Perm.mul_apply]
    exact (ihu t).trans (ihw _)
  | inv w _ ih =>
    have h := ih (O.move w⁻¹ t)
    rw [← Equiv.Perm.mul_apply,← map_mul,mul_inv_cancel,map_one] at h
    exact h.symm

variable {i j : WithTop R.L.Index} (w : D.W) (h : w • i = j)

def classes : R.boundedAt i ≃ R.boundedAt j :=
  (Equiv.sigmaSubtype (β := R.boundedAt) i).symm.trans
    (((O.move w).subtypeEquiv (p := fun t => t.1 = i) (q := fun t => t.1 = j)
      (fun t => by rw [O.projection,← h]; exact (MulAction.injective w).eq_iff.symm)).trans
        (Equiv.sigmaSubtype j))

theorem classes_spec (k : R.boundedAt i) :
    (⟨j,O.classes w h k⟩ : Σ a, R.boundedAt a) = O.move w ⟨i,k⟩ := by
  let t := (O.move w).subtypeEquiv (p := fun t => t.1 = i) (q := fun t => t.1 = j)
    (fun t => by rw [O.projection,← h]; exact (MulAction.injective w).eq_iff.symm)
  exact congrArg Subtype.val ((Equiv.sigmaSubtype (β := R.boundedAt) j).symm_apply_apply
    (t ⟨⟨i,k⟩,rfl⟩))

theorem orbital (k : R.boundedAt i) :
    R.orbitalAt i k = R.orbitalAt j (O.classes w h k) :=
  (O.invariant w ⟨i,k⟩).trans (congrArg R.boundedValue (O.classes_spec w h k).symm)

variable {b : D.Classes} (P : D.Relative b)
    (z : P.inner.levis.Orbit × P.ambient.relative.Orbit)

/-- Correct for the lift used at the base, which need not be the identity. -/
def translate : D.W :=
  P.transport.fibre.translate z *
    (P.transport.fibre.translate (P.inner.levis.base,P.ambient.relative.base))⁻¹

theorem translate_spec :
    translate P z • P.base.1 = (P.transport.fibre.index z).1 := by
  let f (x : P.inner.levis.Orbit × P.ambient.relative.Orbit) : D.W :=
    P.transport.fibre.translate x
  have he (x) : (P.transport.fibre.index x).1 = f x • b.out.val.1 :=
    P.transport.projection (f x)
  rw [Relative.base,he,he,translate,mul_smul]
  exact congrArg (fun t => f z • t) (inv_smul_smul (f _) _)

def atPosition : R.boundedAt P.base.1 ≃ R.boundedAt (P.transport.fibre.index z).1 :=
  O.classes (translate P z) (translate_spec P z)

theorem atPosition_orbital (k : R.boundedAt P.base.1) :
    R.orbitalAt P.base.1 k = R.orbitalAt (P.transport.fibre.index z).1 (O.atPosition P z k) :=
  O.orbital (translate P z) (translate_spec P z) k

end OrbitalAction

namespace Comparison.Normalization.Pullbacks

variable {q : FinitePlace F} {M : CoefficientSystem.{0,0,0,0} F} {X : M.Resolved}
    {H : A.IdentityAuxiliaries p} {K : ∀ e, StableLevel (H.aux e) (H.q e) S}
    {L : H.Sources R K} {D : Y.Original} {C : D.Comparison q (H.FlagPosition R K)}
    {N : C.Normalization} {J : Fibres (C := C) L X}
    {ht : H.TestLaws R K} {hs : A.G.toMultipleGroup.IsQuasiSplit → R.StabilityInputs}
    (P : Pullbacks N J ht hs) (O : D.OrbitalAction) (b : D.Classes)
    (i : (product N J (reference (C := C) b)).block.Index)
    {x : (C.row b).J.model.Y.endoClasses (C.row b).J.places}
    (T : ((P.prod (reference (C := C) b)).data i).ReferenceRow
      (R.X.atLevi (C.relative b).base.1) x)
    (w : (C.relative b).inner.levis.Orbit × (C.relative b).ambient.relative.Orbit)

/-- At the transported label the source orbitals move by the same Weyl
element as the ordinary weighted integral. -/
def ProductPairs : Prop :=
  let z : C.family.LeviPositions := ⟨b,w⟩
  let j := (P.levi z).change.matching.index i
  ∃ t : ((P.prod z).data j).AddedPairs (R.X.atLevi (N.positions.levi z).1)
    ((product N J z).image j),
    (P.levi z).MovesPairs i T t (O.atPosition (C.relative b) w)

theorem measured_of_pairs
    (ho : ∀ k, (C.row b).J.model.Y.weighted (C.row b).J.model.top (C.row b).J.places k =
      R.orbitalAt (C.relative b).base.1 (T.classes k))
    (hp : P.ProductPairs O b i T w) :
    let z : C.family.LeviPositions := ⟨b,w⟩
    (product N J z).Measured (C.row b).J.model.top x ((P.levi z).change.matching.index i) := by
  let z : C.family.LeviPositions := ⟨b,w⟩
  obtain ⟨t,ht'⟩ := hp
  let e := O.atPosition (C.relative b) w
  exact ⟨T.classes.trans e,(P.levi z).measures_of_pairs i T t e ht',
    fun k => (ho k).trans (O.atPosition_orbital (C.relative b) w _)⟩

end Comparison.Normalization.Pullbacks
end LeviLists.Original
end Langlands.Stabilization.Geometric.CoefficientCase.StableLevel
