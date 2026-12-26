import Langlands.Endoscopy.SimultaneousTransfer.LeviBifactor
import Langlands.Endoscopy.SimultaneousTransfer.RegularForward
import Langlands.Representation.Twist.ContinuousCharacterProof

noncomputable section
open Filter Topology
namespace Langlands.Endoscopy.SimultaneousTransfer
open Principal
universe u v z
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {F : Type u} [Field F] {T : Type z} [TopologicalSpace T] {a : T}

private theorem character_germ {H : Type*} [Group H] [TopologicalSpace H]
    [NonarchimedeanGroup H] (χ : H →* ℂˣ) (hc : Continuous χ) (x : H) :
    ∀ᶠ y in 𝓝 x, χ y = χ x :=
  ((RankinSelberg.isLocallyConstant_of_continuous_complex_character χ hc).eventually_eq x).mono
    fun _ h => Units.ext h

namespace RootTerm

/-- The root field, type, dual norm, a-data and χ-data are fixed in these coordinates. -/
structure Motion (r : RootTerm F) (a : T) where
  [topology : TopologicalSpace r.K]
  [division : IsTopologicalDivisionRing r.K]
  [small : NonarchimedeanGroup r.Kˣ]
  character : Continuous r.χ
  z : T → r.Kˣ
  center : z a = r.norm
  continuous : ContinuousAt (fun t => (z t : r.K)) a

def replaceNorm (r : RootTerm F) (z : r.Kˣ) (h : rootArgument r.typeTwo r.dualNorm z r.a ≠ 0) :
    RootTerm F := { r with norm := z, nonzero := h }

private theorem transported {r s : RootTerm F} (h : Bifactor.Transport r s) :
    r.value = s.value := by
  obtain ⟨e, ht, hd, hn, ha, hc⟩ := h
  apply hc
  simp only [Units.val_mk0, rootArgument, ht, hd, apply_ite e, map_one, map_add, map_sub,
    map_div₀, map_pow, hn, ha]

theorem Motion.constant {r : RootTerm F} (M : r.Motion a) :
    ∀ᶠ t in 𝓝 a, ∀ h, (r.replaceNorm (M.z t) h).value = r.value := by
  let := M.topology
  let := M.division
  let := M.small
  let b := Units.mk0 _ r.nonzero
  have hc := character_germ r.χ M.character b
  rw [Units.isEmbedding_val₀.isInducing.nhds_eq_comap] at hc
  obtain ⟨V, hV, hsub⟩ := hc
  have hz : ContinuousAt (fun t => rootArgument r.typeTwo r.dualNorm (M.z t) r.a) a := by
    have hn := M.continuous
    unfold rootArgument
    split_ifs <;> fun_prop (disch := simp)
  have hv : V ∈ 𝓝 (rootArgument r.typeTwo r.dualNorm (M.z a) r.a) := by
    rw [M.center]
    exact hV
  filter_upwards [hz.preimage_mem_nhds hv] with t ht
  intro h
  exact hsub (show Units.mk0 _ h ∈ (Units.val : r.Kˣ → r.K) ⁻¹' V from ht)

end RootTerm

namespace RootProduct

structure Variation (r : T → RootProduct F) (a : T) where
  move : ∀ i, ((r a).term i).Motion a
  identify : ∀ᶠ t in 𝓝 a, ∃ e : (r a).Orbit ≃ (r t).Orbit, ∀ i, ∃ h,
    Bifactor.Transport (((r a).term i).replaceNorm ((move i).z t) h) ((r t).term (e i))

theorem Variation.constant {r : T → RootProduct F} (M : Variation r a) :
    ∀ᶠ t in 𝓝 a, (r t).deltaII = (r a).deltaII := by
  filter_upwards [M.identify, eventually_all.mpr (fun i => (M.move i).constant)] with t he ht
  obtain ⟨e, he⟩ := he
  symm
  apply Fintype.prod_equiv e
  intro i
  obtain ⟨h, htr⟩ := he i
  exact (ht i h).symm.trans (RootTerm.transported htr)

end RootProduct

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

namespace PairingTerm

private theorem transported {p q : PairingTerm F} (h : Bifactor.PairingRestriction p q) :
    p.deltaImp = q.deltaImp := by
  obtain ⟨f, g, hadj, ⟨u, hu⟩, ⟨v, hv⟩⟩ := h
  have hx := q.geometric_cycle
  have hy := p.dual_cycle
  rw [hu] at hx
  rw [hv] at hy
  unfold deltaImp
  rw [hu, hv, p.pairing.change_right _ _ _ p.geometric_cycle (g.cycle q.dual_cycle) hy,
    q.pairing.change_left _ _ _ (f.cycle p.geometric_cycle) q.dual_cycle hx,
    hadj _ _ p.geometric_cycle q.dual_cycle]

def translate (p : PairingTerm F) (x : (GaloisSide F → p.U) × p.S)
    (h : p.X.IsCycle (p.geometric * x)) : PairingTerm F :=
  { p with geometric := p.geometric * x, geometric_cycle := h }

/-- The variation of a geometric class is parametrized by cycles in one complex.
The dual class is fixed there. The comparison allows maps and boundaries on both sides. -/
structure Variation (q : T → PairingTerm F) (a : T) where
  H : Type u
  [group : Group H]
  [topology : TopologicalSpace H]
  [small : NonarchimedeanGroup H]
  cycle : H →* ((GaloisSide F → (q a).U) × (q a).S)
  closed : ∀ h, (q a).X.IsCycle (cycle h)
  shifted : ∀ h, (q a).X.IsCycle ((q a).geometric * cycle h)
  character : Continuous (fun h => (q a).pairing.pair (cycle h) (q a).dual)
  z : T → H
  tends : Tendsto z (𝓝 a) (𝓝 1)
  identify : ∀ᶠ t in 𝓝 a,
    Bifactor.PairingRestriction ((q a).translate (cycle (z t)) (shifted _)) (q t)

namespace Variation
variable {q : T → PairingTerm F} (M : Variation q a)
attribute [instance] group topology small

def evaluation : M.H →* ℂˣ := by
  let e := fun h => (q a).pairing.pair (M.cycle h) (q a).dual
  have mul (h k) : e (h * k) = e h * e k := by
    have hc := M.closed (h * k)
    rw [map_mul] at hc
    unfold e
    rw [map_mul, (q a).pairing.mul_left _ _ _ (M.closed h) (M.closed k) hc (q a).dual_cycle]
  have one : e 1 = 1 := by
    apply mul_left_cancel (a := e 1)
    rw [← mul, one_mul, mul_one]
  exact ⟨⟨e, one⟩, mul⟩

include M in
theorem constant : ∀ᶠ t in 𝓝 a, (q t).deltaImp = (q a).deltaImp := by
  filter_upwards [M.identify, M.tends.eventually
    (character_germ M.evaluation M.character 1)] with t h ht
  rw [map_one] at ht
  change (q a).pairing.pair (M.cycle (M.z t)) (q a).dual = 1 at ht
  rw [← transported h]
  change ((q a).pairing.pair ((q a).geometric * M.cycle (M.z t)) (q a).dual)⁻¹ = _
  rw [(q a).pairing.mul_left _ _ _ (q a).geometric_cycle (M.closed _) (M.shifted _)
    (q a).dual_cycle, ht, mul_one]
  rfl

end Variation
end PairingTerm

namespace Bifactor
variable {D : Type v}

/-- Data along the relative factor with any one fixed second argument. -/
structure Variation (b : Bifactor F D) (x : T → D) (a : T) where
  base : D
  roots : RootProduct.Variation (fun t => b.roots (x t)) a
  pairing : PairingTerm.Variation (fun t => b.cycles (x t) base) a

theorem Variation.constant {b : Bifactor F D} {x : T → D} (M : Variation b x a)
    {Δ : D → ℂˣ} (h : b.IsFactor Δ) : ∀ᶠ t in 𝓝 a, Δ (x t) = Δ (x a) := by
  filter_upwards [M.roots.constant, M.pairing.constant] with t hr hp
  refine mul_right_cancel (show Δ (x t) * (Δ M.base)⁻¹ = Δ (x a) * (Δ M.base)⁻¹ from ?_)
  rw [h, h]
  unfold relative
  rw [hr, hp]

end Bifactor

namespace LocalMatching
open Langlands.GroupScheme
open scoped PointInstances CategoryTheory.MonObj
variable {X : SourceSpace F} {Y : StableSpace F} (A : LocalMatching X Y)

private theorem value_pair (x : A.N.Pairs Y.E) :
    A.N.extend Y.E A.A.Δ x.val.1 x.val.2 = (A.A.Δ x : ℂ) := by
  rw [NormData.extend, dite_eq_left x.property]

theorem extend_constant {x : T → A.N.Pairs Y.E} (M : A.A.relative.Variation x a) :
    ∀ᶠ t in 𝓝 a, A.N.extend Y.E A.A.Δ (x t).val.1 (x t).val.2 =
      A.N.extend Y.E A.A.Δ (x a).val.1 (x a).val.2 := by
  filter_upwards [M.constant A.A.ratio] with t ht
  rw [A.value_pair, A.value_pair, ht]

/-- Analytic construction of a regular branch, allowing the tracks to represent
matching pairs only in a neighborhood of the center. -/
def branchOfVariation [LocallyCompactSpace T] (a : T) (point : T → A.N.rows Y.E)
    (continuous : ContinuousAt (fun t => (point t).val) a)
    (R : ∀ d : A.N.rows Y.E, A.N.Representatives Y.E d.val)
    (track : ↥(R (point a)).reps → T → Regular X.α)
    (center : ∀ j, track j a = j.val)
    (enumerate : ∀ᶠ t in 𝓝 a, ∃ e : ↥(R (point a)).reps ≃ ↥(R (point t)).reps,
      ∀ j, (e j).val = track j t)
    (pairs : ∀ j, ∃ x : T → A.N.Pairs Y.E,
      (∀ᶠ t in 𝓝 a, (x t).val = ((point t).val, (track j t).val)) ∧
        Nonempty (A.A.relative.Variation x a))
    (P : ∀ j, X.D.FullTrack (track j) a) : A.Branch a :=
  BranchData.ofFullTrack
    { point, continuous, R, track, center, enumerate
      factors := by
        intro j
        obtain ⟨x, hx, ⟨M⟩⟩ := pairs j
        filter_upwards [hx, A.extend_constant M] with t ht he
        rw [ht, hx.self_of_nhds] at he
        rw [← center j]
        exact he } P

end LocalMatching
end Langlands.Endoscopy.SimultaneousTransfer
