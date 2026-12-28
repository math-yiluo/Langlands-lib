import Langlands.Stabilization.Geometric.Descent.JordanAssembly

/-! # A common invariant basis for multiple Jordan slices -/

noncomputable section

open Langlands.Global
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

open DistributionBasis.Block

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T}

/-- An ordinary slice with its own connected descendant, tests and local extension data. -/
structure OrdinarySlice (A : DistributionBasis χ S T) where
  H : GlobalKGroup F
  j : G.Indices S
  k : H.Indices S
  x : Q.ComponentPoints S (q.indicesAt S j)
  d : LocalDescendant q x k
  Z : GlobalCentralTorus H
  ζ : Z.Character
  U : GeometricTests ζ S
  D : DistributionBasis ζ S U
  J : JordanSlice d χ ζ
  R : J.GermTransport A D .ordinary
  part : χ.Part S
  cls : χ.SS S
  input : R.BlockInput part cls

namespace OrdinarySlice

variable (X Y : OrdinarySlice A)

abbrev Unip := ↥(X.D.ΓunipAt X.k)

abbrev Orbits := ↥(Set.range (X.d.invariantOrbit X.D))

def vector : X.Orbits → T.space →ₗ[ℂ] ℂ :=
  orbitVector (X.d.invariantOrbit X.D) X.R.ordinary

def orbit (a : X.Unip) : X.Orbits := ⟨X.d.invariantOrbit X.D a, Set.mem_range_self _⟩

theorem vector_orbit (a : X.Unip) : X.vector (X.orbit a) = X.R.ordinary a :=
  orbitVector_eq _ _ (fun b c he => (X.R.ordinary_eq_iff X.input.compatible b c).mpr
    ((X.d.invariantOrbit_eq_iff X.input.compatible b c).mp he)) a

theorem vector_injective : Function.Injective X.vector :=
  (X.R.independent_ordinary X.input.compatible).injective

theorem vector_range : Set.range X.vector = X.R.transported :=
  X.R.ordinary_range X.input.compatible

/-- Every unipotent form on the first slice has a partner on the second
giving the same evaluations on tests with a common ambient germ. -/
def Agrees : Prop :=
  ∀ a : X.Unip, ∃ b : Y.Unip, ∀ (f : T.space) (v : X.U.space) (w : Y.U.space),
    X.J.ambientGerm A .ordinary f = X.J.descendantGerm X.D .ordinary v →
    Y.J.ambientGerm A .ordinary f = Y.J.descendantGerm Y.D .ordinary w →
    X.D.invariant a.val v = Y.D.invariant b.val w

theorem agrees_iff : X.Agrees Y ↔ X.R.transported ⊆ Y.R.transported := by
  rw [X.R.transported_ordinary, Y.R.transported_ordinary]
  constructor
  · rintro h _ ⟨a, rfl⟩
    obtain ⟨b, hb⟩ := h a
    refine ⟨b, LinearMap.ext fun f => ?_⟩
    obtain ⟨v, hv⟩ := X.R.exists_test f
    obtain ⟨w, hw⟩ := Y.R.exists_test f
    unfold JordanSlice.GermTransport.ordinary
    rw [Y.R.transport_eval _ hw, X.R.transport_eval _ hv]
    exact (hb f v w hv hw).symm
  · intro h a
    obtain ⟨b, hb⟩ := h (Set.mem_range_self a)
    refine ⟨b, fun f v w hv hw => ?_⟩
    have he := LinearMap.congr_fun hb f
    unfold JordanSlice.GermTransport.ordinary at he
    rw [Y.R.transport_eval _ hw, X.R.transport_eval _ hv] at he
    exact he.symm

/-- Realization is in the same assembled basis for every slice. -/
def Realized (L : ∀ p c, A.Block p c) : Prop :=
  (X.R.onBlocks L).BasisOn (X.J.ordinaryFamily (assemble L) X.part)

theorem realized_iff (L : ∀ p c, A.Block p c) :
    X.Realized L ↔ Set.range (L X.part X.cls).form = X.R.transported := by
  have hr : Set.range (X.J.ordinaryFamily (assemble L) X.part) =
      Set.range (L X.part X.cls).form := by
    rw [← assemble_range]
    have he : X.J.OrdinaryLabels (assemble L) X.part =
        (assemble L).blockLabels X.part X.cls := by
      ext i
      change ((assemble L).semisimple ⟨X.part,i⟩).val =
        q.globalKernel.orbit (q.globalKernel.domain S) X.j X.J.s.val ↔
        (assemble L).semisimple ⟨X.part,i⟩ = X.cls
      rw [← X.input.orbit, Subtype.val_inj]
    rw [← he, Set.image_eq_range]
    rfl
  rw [← hr, ← X.R.onBlocks_transported L]
  exact ⟨fun h => (h.range_eq (X.J.independent_ordinaryFamily (assemble L) X.part)).symm,
    (X.R.onBlocks L).basisOn_of_range⟩

/-- Compatibility only needs to be checked when both the part and the
ordinary semisimple class agree. -/
def Compatible (W : Set (OrdinarySlice A)) : Prop :=
  ∀ X ∈ W, ∀ Y ∈ W, X.part = Y.part → X.cls = Y.cls → X.Agrees Y

variable {W : Set (OrdinarySlice A)} {X Y}

theorem Compatible.transported_eq (h : Compatible W) (hx : X ∈ W) (hy : Y ∈ W)
    (hp : X.part = Y.part) (hc : X.cls = Y.cls) : X.R.transported = Y.R.transported :=
  Set.Subset.antisymm ((X.agrees_iff Y).mp (h X hx Y hy hp hc))
    ((Y.agrees_iff X).mp (h Y hy X hx hp.symm hc.symm))

theorem compatible_iff (W : Set (OrdinarySlice A)) :
    Compatible W ↔ ∃ L : ∀ p c, A.Block p c, ∀ X ∈ W, X.Realized L := by
  constructor
  · intro h
    have one (p : χ.Part S) (c : χ.SS S) : ∃ b : A.Block p c,
        ∀ X ∈ W, X.part = p → X.cls = c → Set.range b.form = X.R.transported := by
      by_cases hm : ∃ X ∈ W, X.part = p ∧ X.cls = c
      · obtain ⟨X, hx, rfl, rfl⟩ := hm
        refine ⟨X.input.block, fun Y hy hp hc => ?_⟩
        exact X.vector_range.trans (h.transported_eq hx hy hp.symm hc.symm)
      · exact ⟨A.originalBlock p c, fun X hx hp hc => (hm ⟨X, hx, hp, hc⟩).elim⟩
    choose L hL using one
    exact ⟨L, fun X hx => (X.realized_iff L).mpr (hL _ _ X hx rfl rfl)⟩
  · rintro ⟨L, hL⟩ X hx Y hy hp hc
    apply (X.agrees_iff Y).mpr
    rw [← (X.realized_iff L).mp (hL X hx), ← (Y.realized_iff L).mp (hL Y hy), hp, hc]

/-- The unique orbit correspondence between two compatible slices of a block. -/
def transition (he : X.R.transported = Y.R.transported) : X.Orbits ≃ Y.Orbits :=
  orbitLabelEquiv (X.d.invariantOrbit X.D) X.R.ordinary Y.vector Y.vector_injective
    (fun a b => (X.d.invariantOrbit_eq_iff X.input.compatible a b).trans
      (X.R.ordinary_eq_iff X.input.compatible a b).symm)
    (X.R.transported_ordinary.symm.trans (he.trans Y.vector_range.symm))

theorem transition_vector (he : X.R.transported = Y.R.transported) (i : X.Orbits) :
    Y.vector (transition he i) = X.vector i := by
  obtain ⟨_, a, rfl⟩ := i
  change Y.vector (transition he (X.orbit a)) = X.vector (X.orbit a)
  rw [X.vector_orbit]
  unfold transition orbit
  exact orbitLabelEquiv_apply _ _ _ _ _ _ _

theorem transition_unique (he : X.R.transported = Y.R.transported)
    (e : X.Orbits → Y.Orbits) (h : ∀ i, Y.vector (e i) = X.vector i) :
    e = transition he :=
  funext fun i => Y.vector_injective ((h i).trans (transition_vector he i).symm)

theorem transition_trans {Z' : OrdinarySlice A} (h : X.R.transported = Y.R.transported)
    (h' : Y.R.transported = Z'.R.transported) :
    (transition h).trans (transition h') = transition (h.trans h') := by
  apply Equiv.ext
  intro i
  apply Z'.vector_injective
  rw [Equiv.trans_apply, transition_vector, transition_vector, transition_vector]

end OrdinarySlice
end Langlands.Stabilization.Geometric.Descent
