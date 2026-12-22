import Langlands.Stabilization.Geometric.Descent.StableAction
import Langlands.Stabilization.Geometric.Descent.StableLocalization
import Langlands.Stabilization.Geometric.Descent.ConnectedCentralizer
import Langlands.Stabilization.Geometric.CoefficientFamilies

/-! # The global stable unipotent orbit and its normalized coefficient sum -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent.StableCompatible

variable {F : Type u} [Field F] [NumberField F] {G Q H : GlobalKGroup F}
    {S : Finset (Place F)} {j : G.Indices S} {k : H.Indices S}
    {q : GlobalCentralExtension G Q} {x : Q.ComponentPoints S (q.indicesAt S j)}
    {Z : GlobalCentralTorus H} {ζ : Z.Character} {T : GeometricTests ζ S}
    {d : LocalDescendant q x k} {D : DistributionBasis ζ S T}
    (h : StableCompatible d D) (hs : Function.Surjective d.stableProjection)

/-- The local ambiguity of a stable Jordan decomposition. -/
def localOrbit (b : ↥D.Δunip) : Set ↥D.Δunip := Set.range fun c => h.action hs c b

theorem localOrbit_finite (b : ↥D.Δunip) : (h.localOrbit hs b).Finite := Set.finite_range _

theorem mem_localOrbit_iff (b b' : ↥D.Δunip) : b' ∈ h.localOrbit hs b ↔
    ∃ a : d.stablePairs, ∀ f t, StablePullback d a f t → D.stableUnip b' f = D.stableUnip b t := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨a, rfl⟩ := hs c
    exact ⟨a, (h.translate_eq_iff _ _ _).mp ((h.action_projection hs a b).symm.trans hc)⟩
  · rintro ⟨a, ha⟩
    exact ⟨_, (h.action_projection hs a b).trans ((h.translate_eq_iff _ _ _).mpr ha)⟩

variable (i : Q.Index) (s : (Q.component i).points)
    (hx : (⟨q.indicesAt S j, x⟩ : Q.Points S) = ⟨Q.indices S i, Q.rationalAt S i s⟩)

/-- The action obtained by restricting along the diagonal of the global
component scheme of the chosen representative. -/
def globalAction : StableComponents (Q.component i).reductive s →* Equiv.Perm ↥D.Δunip :=
  (h.action hs).comp (stableDiagonalAt Q S i s _ hx)

/-- The orbit in the inner sum of (2.9). -/
def globalOrbit (b : ↥D.Δunip) : Set ↥D.Δunip := Set.range fun c => h.globalAction hs i s hx c b

theorem globalOrbit_subset_localOrbit (b : ↥D.Δunip) :
    h.globalOrbit hs i s hx b ⊆ h.localOrbit hs b := by
  rintro _ ⟨c, rfl⟩
  exact ⟨stableDiagonalAt Q S i s _ hx c, rfl⟩

theorem globalOrbit_finite (b : ↥D.Δunip) : (h.globalOrbit hs i s hx b).Finite :=
  Set.finite_range _

theorem globalOrbit_eq_iff (a b : ↥D.Δunip) :
    h.globalOrbit hs i s hx a = h.globalOrbit hs i s hx b ↔ a ∈ h.globalOrbit hs i s hx b := by
  let := MulAction.compHom ↥D.Δunip (h.globalAction hs i s hx)
  exact MulAction.orbit_eq_iff (G := StableComponents (Q.component i).reductive s) (a := a) (b := b)

variable (C : CoefficientFamilies.{u,v,w,r} D) (hH : H.toMultipleGroup.IsQuasiSplit)

/-- The sum of the descendant's stable elliptic coefficients over distinct
indices in the global orbit, divided by the global component order. -/
def normalizedOrbit (b : ↥D.Δunip) : ℂ :=
  (Nat.card (StableComponents (Q.component i).reductive s) : ℂ)⁻¹ *
    ∑ a ∈ (h.globalOrbit_finite hs i s hx b).toFinset, C.bEll hH a.val

theorem normalizedOrbit_eq {a b : ↥D.Δunip} (ha : a ∈ h.globalOrbit hs i s hx b) :
    h.normalizedOrbit hs i s hx C hH a = h.normalizedOrbit hs i s hx C hH b := by
  have he : (h.globalOrbit_finite hs i s hx a).toFinset =
      (h.globalOrbit_finite hs i s hx b).toFinset := by
    ext c
    simp only [Set.Finite.mem_toFinset, (h.globalOrbit_eq_iff hs i s hx a b).mpr ha]
  unfold normalizedOrbit
  rw [he]

theorem normalizedOrbit_of_connected
    (hc : ConnectedSpace (fullCentralizer (Q.component i).reductive s).group.X.left)
    (b : ↥D.Δunip) : h.normalizedOrbit hs i s hx C hH b = C.bEll hH b.val := by
  have hsub : Subsingleton (StableComponents (Q.component i).reductive s) :=
    (Components.model _).subsingleton_of_connected
  have he : (h.globalOrbit_finite hs i s hx b).toFinset = {b} := by
    ext a
    rw [Set.Finite.mem_toFinset, Finset.mem_singleton]
    constructor
    · rintro ⟨c, rfl⟩
      simp [hsub.elim c 1]
    · rintro rfl
      exact ⟨1, by simp⟩
  simp [normalizedOrbit, he]

end Langlands.Stabilization.Geometric.Descent.StableCompatible
