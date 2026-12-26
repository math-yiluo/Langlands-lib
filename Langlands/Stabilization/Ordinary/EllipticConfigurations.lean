import Langlands.Stabilization.Ordinary.EllipticTorusWeights
import Langlands.Stabilization.Ordinary.EllipticFiniteness
import Langlands.Stabilization.Ordinary.UnramifiedOpenSubgroups
import Langlands.Stabilization.Elliptic.OpenKernel

/-! # Elliptic configurations around a fixed maximal torus of the dual group -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.EllipticTorus

open Langlands.Global Langlands.Endoscopy.Global Langlands.Endoscopy.Data
open Langlands.Endoscopy.Parameter Langlands.Stabilization.StandardModel

variable {F : Type} [Field F] [NumberField F] {S : Setting F}

/-- A diagonalized torus of the dual group `Ĝ` which is its own centralizer in `Ĝ`. -/
structure TorusFrame (S : Setting F) where
  r : ℕ
  T : Subgroup (ComplexGL S.L.n)
  p : ComplexGL S.L.n
  a : Fin S.L.n → Fin r → ℤ
  torus : IsTorusData T p a
  le : T ≤ S.dual
  cent : S.dual ⊓ Subgroup.centralizer (T : Set (ComplexGL S.L.n)) = T

namespace TorusFrame

variable (Θ : TorusFrame S)

/-- The normalizer of the torus. -/
abbrev N : Subgroup (ComplexGL S.L.n) := Subgroup.normalizer (Θ.T : Set (ComplexGL S.L.n))

theorem mem_T_of_commute {g : ComplexGL S.L.n} (hg : g ∈ S.dual)
    (hc : ∀ t ∈ Θ.T, t * g = g * t) : g ∈ Θ.T := by
  rw [← Θ.cent]
  exact ⟨hg, Subgroup.mem_centralizer_iff.2 hc⟩

theorem conj_apply (g : Θ.N) (t : Θ.T) :
    ((Θ.T.normalizerMonoidHom g t : Θ.T) : ComplexGL S.L.n) =
      (g : ComplexGL S.L.n) * t * (g : ComplexGL S.L.n)⁻¹ := rfl

theorem mem_N_of_centralizes {g : ComplexGL S.L.n} (hg : ∀ t ∈ Θ.T, g * t * g⁻¹ = t) :
    g ∈ Θ.N := by
  rw [Subgroup.mem_normalizer_iff]
  intro t
  constructor
  · intro ht
    rw [hg t ht]
    exact ht
  · intro ht
    have h1 := hg _ ht
    have e : t = g * t * g⁻¹ := by
      calc t = g⁻¹ * (g * t * g⁻¹) * g := by group
        _ = g⁻¹ * (g * (g * t * g⁻¹) * g⁻¹) * g := by rw [h1]
        _ = g * t * g⁻¹ := by group
    rw [e]
    exact ht

theorem normalizerMonoidHom_eq_one {g : ComplexGL S.L.n} (hg : ∀ t ∈ Θ.T, g * t * g⁻¹ = t) :
    Θ.T.normalizerMonoidHom ⟨g, Θ.mem_N_of_centralizes hg⟩ = 1 :=
  MulEquiv.ext fun t => Subtype.ext (hg t t.2)

/-- The torus is commutative. -/
instance commGroup : CommGroup Θ.T :=
  { Θ.T.toGroup with mul_comm := fun a b => Subtype.ext (Θ.torus.mul_comm a.2 b.2) }

end TorusFrame

/-- The preimage of `𝒢` under `g ↦ (g, 1)`. When `𝒢 ≤ S.L.group`, this identifies
with the intersection of `𝒢` with the embedded dual group `Ĝ`. -/
abbrev dualOf (𝒢 : Subgroup (ComplexGL S.L.n × S.W)) : Subgroup (ComplexGL S.L.n) :=
  𝒢.comap (MonoidHom.inl (ComplexGL S.L.n) S.W)

/-- The properties of an elliptic global datum `(𝒢, s)` unramified outside `V`, or of a conjugate
of one, together with a continuous homomorphism `σ` on the Galois group over whose kernel the
datum contains elements centralizing its dual group. -/
structure IsPreConfig (V : Finset (Place F))
    (𝒢 : Subgroup (ComplexGL S.L.n × S.W)) (s : ComplexGL S.L.n)
    (σ : Field.absoluteGaloisGroup F →* ComplexGL S.L.n) : Prop where
  le : 𝒢 ≤ S.L.group
  dual_eq : (dualOf 𝒢 : Set (ComplexGL S.L.n)) =
    connectedComponentIn {g | g ∈ S.dual ∧ s * g = g * s} 1
  algebraic : Algebraic (dualOf 𝒢)
  connected : IsConnected (dualOf 𝒢 : Set (ComplexGL S.L.n))
  split : ∀ w : S.W, ∃ g : ComplexGL S.L.n, (g, w) ∈ 𝒢
  cocycle : ∀ u ∈ 𝒢, s * u.1 * s⁻¹ * u.1⁻¹ ∈ center S.L
  elliptic : connectedComponentIn {h | h ∈ dualOf 𝒢 ∧ ∀ u ∈ 𝒢,
      MonoidHom.inl (ComplexGL S.L.n) S.W h * u = u * MonoidHom.inl (ComplexGL S.L.n) S.W h} 1 ⊆
    (center S.L : Set (ComplexGL S.L.n))
  continuous : Continuous σ
  fibre : ∀ w : S.W, σ (S.projection w) = 1 →
    ∃ g : ComplexGL S.L.n, (g, w) ∈ 𝒢 ∧ ∀ y ∈ dualOf 𝒢, g * y * g⁻¹ = y
  unramified : ∀ v : FinitePlace F, (Sum.inr v : Place F) ∉ V → ∀ w ∈ S.weilInertia v,
    ∃ g : ComplexGL S.L.n, (g, S.localization (.inr v) w) ∈ 𝒢 ∧
      ∀ y ∈ dualOf 𝒢, g * y * g⁻¹ = y

/-- A configuration around the torus of `Θ`: an `IsPreConfig` whose element `s` lies in the
torus. -/
structure IsConfig (Θ : TorusFrame S) (V : Finset (Place F))
    (𝒢 : Subgroup (ComplexGL S.L.n × S.W)) (s : ComplexGL S.L.n)
    (σ : Field.absoluteGaloisGroup F →* ComplexGL S.L.n) : Prop
    extends IsPreConfig V 𝒢 s σ where
  s_mem : s ∈ Θ.T

/-- The pairs `(τ, ω)` such that some element of `𝒢` normalizing the torus induces `ω` on it and
lies over an element of `W` whose image under `σ` agrees with that of `τ`. -/
def gammaBar (Θ : TorusFrame S) (𝒢 : Subgroup (ComplexGL S.L.n × S.W))
    (σ : Field.absoluteGaloisGroup F →* ComplexGL S.L.n) :
    Subgroup (Field.absoluteGaloisGroup F × MulAut Θ.T) where
  carrier := {x | ∃ u ∈ 𝒢, ∃ hu : u.1 ∈ Θ.N, σ (S.projection u.2) = σ x.1 ∧
    Θ.T.normalizerMonoidHom ⟨u.1, hu⟩ = x.2}
  one_mem' := ⟨1, 𝒢.one_mem, Θ.N.one_mem, by simp,
    by show Θ.T.normalizerMonoidHom 1 = 1; exact map_one _⟩
  mul_mem' := by
    rintro x y ⟨u, hu, hun, hσ, hΦ⟩ ⟨u', hu', hu'n, hσ', hΦ'⟩
    refine ⟨u * u', 𝒢.mul_mem hu hu', Θ.N.mul_mem hun hu'n, ?_, ?_⟩
    · simp only [Prod.snd_mul, Prod.fst_mul, map_mul, hσ, hσ']
    · show Θ.T.normalizerMonoidHom (⟨u.1, hun⟩ * ⟨u'.1, hu'n⟩) = (x * y).2
      rw [map_mul, hΦ, hΦ']
      rfl
  inv_mem' := by
    rintro x ⟨u, hu, hun, hσ, hΦ⟩
    refine ⟨u⁻¹, 𝒢.inv_mem hu, Θ.N.inv_mem hun, ?_, ?_⟩
    · simp only [Prod.snd_inv, Prod.fst_inv, map_inv, hσ]
    · show Θ.T.normalizerMonoidHom (⟨u.1, hun⟩⁻¹) = x⁻¹.2
      rw [map_inv, hΦ]
      rfl

theorem mem_gammaBar {Θ : TorusFrame S} {𝒢 : Subgroup (ComplexGL S.L.n × S.W)}
    {σ : Field.absoluteGaloisGroup F →* ComplexGL S.L.n}
    {x : Field.absoluteGaloisGroup F × MulAut Θ.T} :
    x ∈ gammaBar Θ 𝒢 σ ↔ ∃ u ∈ 𝒢, ∃ hu : u.1 ∈ Θ.N, σ (S.projection u.2) = σ x.1 ∧
      Θ.T.normalizerMonoidHom ⟨u.1, hu⟩ = x.2 := Iff.rfl

/-- The index pairs on which the weights of `s` agree. -/
def weightRel (Θ : TorusFrame S) (s : ComplexGL S.L.n) : Set (Fin S.L.n × Fin S.L.n) :=
  {ij | weight Θ.p s ij.1 = weight Θ.p s ij.2}

/-- The index pairs at which some element of `Ĝ` has a nonzero entry after conjugation by `p`. -/
def supportPairs (Θ : TorusFrame S) : Set (Fin S.L.n × Fin S.L.n) :=
  {ij | ∃ g ∈ S.dual, (Θ.p * g * Θ.p⁻¹).val ij.1 ij.2 ≠ 0}

/-- The ratios of the weights of `s` along `supportPairs`. -/
def weightRatio (Θ : TorusFrame S) (s : ComplexGL S.L.n) : supportPairs Θ → ℂ :=
  fun ij => weight Θ.p s ij.1.1 / weight Θ.p s ij.1.2

/-- The invariant of a configuration. -/
def invariant (Θ : TorusFrame S) (𝒢 : Subgroup (ComplexGL S.L.n × S.W)) (s : ComplexGL S.L.n)
    (σ : Field.absoluteGaloisGroup F →* ComplexGL S.L.n) :
    Set (Fin S.L.n × Fin S.L.n) × Subgroup (Field.absoluteGaloisGroup F × MulAut Θ.T) ×
      (supportPairs Θ → ℂ) :=
  (weightRel Θ s, gammaBar Θ 𝒢 σ, weightRatio Θ s)

namespace IsConfig

variable {Θ : TorusFrame S} {V : Finset (Place F)} {𝒢 : Subgroup (ComplexGL S.L.n × S.W)}
  {s : ComplexGL S.L.n} {σ : Field.absoluteGaloisGroup F →* ComplexGL S.L.n}

theorem dualOf_le (hC : IsConfig Θ V 𝒢 s σ) : dualOf 𝒢 ≤ S.dual :=
  fun _ hg => hC.le hg

theorem conj_mem_dualOf {u : ComplexGL S.L.n × S.W} (hu : u ∈ 𝒢) {y : ComplexGL S.L.n}
    (hy : y ∈ dualOf 𝒢) : u.1 * y * u.1⁻¹ ∈ dualOf 𝒢 := by
  have h := 𝒢.mul_mem (𝒢.mul_mem hu (Subgroup.mem_comap.1 hy)) (𝒢.inv_mem hu)
  show MonoidHom.inl (ComplexGL S.L.n) S.W (u.1 * y * u.1⁻¹) ∈ 𝒢
  convert h using 1
  ext <;> simp

theorem mem_cent (hC : IsConfig Θ V 𝒢 s σ) {h : ComplexGL S.L.n} (hh : h ∈ dualOf 𝒢) :
    s * h = h * s := by
  have h1 : h ∈ connectedComponentIn {g | g ∈ S.dual ∧ s * g = g * s} 1 := by
    rw [← hC.dual_eq]
    exact hh
  exact (connectedComponentIn_subset _ _ h1).2

theorem T_le (hC : IsConfig Θ V 𝒢 s σ) : Θ.T ≤ dualOf 𝒢 := by
  intro t ht
  have hsub : (Θ.T : Set (ComplexGL S.L.n)) ⊆ {g | g ∈ S.dual ∧ s * g = g * s} :=
    fun g hg => ⟨Θ.le hg, Θ.torus.mul_comm hC.s_mem hg⟩
  have h1 : t ∈ connectedComponentIn {g | g ∈ S.dual ∧ s * g = g * s} 1 :=
    connectedComponentIn_mono 1 hsub (Θ.torus.mem_connectedComponentIn ht)
  rw [← hC.dual_eq] at h1
  exact h1

theorem isMaximal (hC : IsConfig Θ V 𝒢 s σ) : IsMaximalMatrixTorus (dualOf 𝒢) Θ.T := by
  refine ⟨⟨Θ.r, Θ.p, Θ.a, Θ.torus⟩, hC.T_le, fun U hU hTU hUH =>
    le_antisymm (fun u hu => ?_) hTU⟩
  exact Θ.mem_T_of_commute (hC.dualOf_le (hUH hu)) fun t ht =>
    Elliptic.DualRealization.IsMatrixTorus.mul_comm hU (hTU ht) hu

theorem map_conj_dualOf {u : ComplexGL S.L.n × S.W} (hu : u ∈ 𝒢) :
    (dualOf 𝒢).map (MulAut.conj u.1).toMonoidHom = dualOf 𝒢 := by
  ext y
  rw [mem_map_conj]
  constructor
  · intro h
    have h1 := conj_mem_dualOf hu h
    have e : u.1 * (u.1⁻¹ * y * u.1) * u.1⁻¹ = y := by group
    rwa [e] at h1
  · intro h
    have h1 := conj_mem_dualOf (𝒢.inv_mem hu) h
    simpa using h1

/-- Conjugacy of maximal tori in `𝒢 ∩ Ĝ`: every element of `𝒢` normalizes the torus after
multiplication by an element of `𝒢 ∩ Ĝ`. -/
theorem exists_normalizer (hconj : MatrixMaximalTorusConjugacyStatement)
    (hC : IsConfig Θ V 𝒢 s σ) {u : ComplexGL S.L.n × S.W} (hu : u ∈ 𝒢) :
    ∃ h ∈ dualOf 𝒢, h * u.1 ∈ Θ.N := by
  have hmax := IsMaximalMatrixTorus.map_conj hC.isMaximal u.1
  rw [map_conj_dualOf hu] at hmax
  obtain ⟨h, hh, hT⟩ := hconj (dualOf 𝒢) hC.algebraic hC.connected _ _ hmax hC.isMaximal
  refine ⟨h, hh, Subgroup.mem_normalizer_iff.2 fun t => ?_⟩
  have e : h * u.1 * t * (h * u.1)⁻¹ = h * (u.1 * t * u.1⁻¹) * h⁻¹ := by group
  rw [e, ← hT, mem_map_conj]
  have e2 : u.1⁻¹ * (u.1 * t * u.1⁻¹) * u.1 = t := by group
  rw [e2]

theorem mem_gammaBar_of (hconj : MatrixMaximalTorusConjugacyStatement)
    (hC : IsConfig Θ V 𝒢 s σ) {u : ComplexGL S.L.n × S.W} (hu : u ∈ 𝒢) :
    ∃ h ∈ dualOf 𝒢, ∃ hn : h * u.1 ∈ Θ.N,
      (S.projection u.2, Θ.T.normalizerMonoidHom ⟨h * u.1, hn⟩) ∈ gammaBar Θ 𝒢 σ := by
  obtain ⟨h, hh, hn⟩ := hC.exists_normalizer hconj hu
  refine ⟨h, hh, hn, MonoidHom.inl (ComplexGL S.L.n) S.W h * u,
    𝒢.mul_mem (Subgroup.mem_comap.1 hh) hu, hn, ?_, rfl⟩
  simp

/-- An element of the L-group lies in `𝒢` as soon as, after multiplication by an element of
`𝒢 ∩ Ĝ`, it normalizes the torus with automorphism and Galois image recorded in `gammaBar`. -/
theorem mem_of_gammaBar (hC : IsConfig Θ V 𝒢 s σ) {u : ComplexGL S.L.n × S.W}
    (hu : u ∈ S.L.group) {h : ComplexGL S.L.n} (hh : h ∈ dualOf 𝒢) (hn : h * u.1 ∈ Θ.N)
    (hΓ : (S.projection u.2, Θ.T.normalizerMonoidHom ⟨h * u.1, hn⟩) ∈ gammaBar Θ 𝒢 σ) :
    u ∈ 𝒢 := by
  obtain ⟨u', hu', hu'n, hσ, hΦ⟩ := hΓ
  have hw : σ (S.projection (u.2 * u'.2⁻¹)) = 1 := by
    rw [map_mul, map_inv, map_mul, map_inv, hσ, mul_inv_cancel]
  obtain ⟨g, hg, hgc⟩ := hC.fibre _ hw
  have hhL : MonoidHom.inl (ComplexGL S.L.n) S.W h ∈ S.L.group :=
    hC.le (Subgroup.mem_comap.1 hh)
  have hcL : MonoidHom.inl (ComplexGL S.L.n) S.W (h * u.1 * u'.1⁻¹ * g⁻¹) ∈ S.L.group := by
    have h1 := S.L.group.mul_mem (S.L.group.mul_mem (S.L.group.mul_mem hhL hu)
      (S.L.group.inv_mem (hC.le hu'))) (S.L.group.inv_mem (hC.le hg))
    convert h1 using 1
    refine Prod.ext ?_ ?_ <;>
      simp only [Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv, MonoidHom.inl_apply]
    group
  have hcT : h * u.1 * u'.1⁻¹ * g⁻¹ ∈ Θ.T := by
    refine Θ.mem_T_of_commute hcL fun t ht => ?_
    have ht' : u'.1⁻¹ * t * u'.1 ∈ Θ.T := by
      have h1 := (Subgroup.mem_normalizer_iff.1 (Θ.N.inv_mem hu'n) t).1 ht
      simpa using h1
    have hΦt : u'.1 * (u'.1⁻¹ * t * u'.1) * u'.1⁻¹ =
        h * u.1 * (u'.1⁻¹ * t * u'.1) * (h * u.1)⁻¹ :=
      congrArg (fun φ : MulAut Θ.T => ((φ (⟨u'.1⁻¹ * t * u'.1, ht'⟩ : Θ.T) : Θ.T) : ComplexGL S.L.n)) hΦ
    have e1 : u'.1 * (u'.1⁻¹ * t * u'.1) * u'.1⁻¹ = t := by group
    rw [e1] at hΦt
    have hgt := hgc t (hC.T_le ht)
    calc t * (h * u.1 * u'.1⁻¹ * g⁻¹)
        = h * u.1 * (u'.1⁻¹ * t * u'.1) * (h * u.1)⁻¹ * (h * u.1 * u'.1⁻¹ * g⁻¹) := by
          rw [← hΦt]
      _ = h * u.1 * u'.1⁻¹ * (g⁻¹ * (g * t * g⁻¹)) := by group
      _ = h * u.1 * u'.1⁻¹ * g⁻¹ * t := by rw [hgt]; group
  have hcG : MonoidHom.inl (ComplexGL S.L.n) S.W (h * u.1 * u'.1⁻¹ * g⁻¹) ∈ 𝒢 := hC.T_le hcT
  have hnG := 𝒢.mul_mem (𝒢.inv_mem (Subgroup.mem_comap.1 hh)) (𝒢.mul_mem (𝒢.mul_mem hcG hg) hu')
  convert hnG using 1
  refine Prod.ext ?_ ?_ <;>
    simp only [Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv, MonoidHom.inl_apply] <;>
    group

theorem centSet_eq (hs : s ∈ Θ.T) {s' : ComplexGL S.L.n} (hs' : s' ∈ Θ.T)
    (hR : weightRel Θ s = weightRel Θ s') :
    {g | g ∈ S.dual ∧ s * g = g * s} = {g | g ∈ S.dual ∧ s' * g = g * s'} := by
  have hw : ∀ i j, weight Θ.p s i = weight Θ.p s j ↔ weight Θ.p s' i = weight Θ.p s' j :=
    fun i j => by
      have h1 := congrArg (fun R => (i, j) ∈ R) hR
      simpa [weightRel] using h1
  ext g
  simp only [Set.mem_ofPred_eq]
  rw [eq_comm (a := s * g), eq_comm (a := s' * g), Θ.torus.commute_iff hs,
    Θ.torus.commute_iff hs']
  simp only [hw]

theorem dualOf_eq (hC : IsConfig Θ V 𝒢 s σ) {𝒢' : Subgroup (ComplexGL S.L.n × S.W)}
    {s' : ComplexGL S.L.n} {σ' : Field.absoluteGaloisGroup F →* ComplexGL S.L.n}
    (hC' : IsConfig Θ V 𝒢' s' σ') (hR : weightRel Θ s = weightRel Θ s') :
    dualOf 𝒢 = dualOf 𝒢' :=
  SetLike.coe_injective (by rw [hC.dual_eq, hC'.dual_eq, centSet_eq hC.s_mem hC'.s_mem hR])

theorem le_of_invariant (hconj : MatrixMaximalTorusConjugacyStatement)
    (hC : IsConfig Θ V 𝒢 s σ) {𝒢' : Subgroup (ComplexGL S.L.n × S.W)}
    {s' : ComplexGL S.L.n} {σ' : Field.absoluteGaloisGroup F →* ComplexGL S.L.n}
    (hC' : IsConfig Θ V 𝒢' s' σ') (hR : weightRel Θ s = weightRel Θ s')
    (hΓ : gammaBar Θ 𝒢 σ = gammaBar Θ 𝒢' σ') : 𝒢 ≤ 𝒢' := by
  intro u hu
  obtain ⟨h, hh, hn, hm⟩ := hC.mem_gammaBar_of hconj hu
  rw [hΓ] at hm
  rw [hC.dualOf_eq hC' hR] at hh
  exact hC'.mem_of_gammaBar (hC.le hu) hh hn hm

theorem exists_center_of_weightRatio (hs : s ∈ Θ.T) {s' : ComplexGL S.L.n} (hs' : s' ∈ Θ.T)
    (h : weightRatio Θ s = weightRatio Θ s') : ∃ z ∈ center S.L, s = z * s' := by
  have hc := Θ.T.mul_mem hs (Θ.T.inv_mem hs')
  refine ⟨s * s'⁻¹, ⟨Θ.le hc, Subgroup.mem_centralizer_iff.2 fun g hg => ?_⟩, by group⟩
  refine (Θ.torus.commute_iff hc g).2 fun i j hij => ?_
  have h1 := congrFun h ⟨(i, j), g, hg, hij⟩
  simp only [weightRatio] at h1
  rw [Θ.torus.weight_mul hs (Θ.T.inv_mem hs'), Θ.torus.weight_mul hs (Θ.T.inv_mem hs'),
    Θ.torus.weight_inv hs', Θ.torus.weight_inv hs', ← div_eq_mul_inv, ← div_eq_mul_inv,
    div_eq_div_iff (Θ.torus.weight_ne_zero hs' i) (Θ.torus.weight_ne_zero hs' j)]
  rw [div_eq_div_iff (Θ.torus.weight_ne_zero hs j) (Θ.torus.weight_ne_zero hs' j)] at h1
  linear_combination h1

/-- Configurations with the same invariant have the same group, and elements `s` differing by
the centre. -/
theorem eq_of_invariant_eq (hconj : MatrixMaximalTorusConjugacyStatement)
    (hC : IsConfig Θ V 𝒢 s σ) {𝒢' : Subgroup (ComplexGL S.L.n × S.W)}
    {s' : ComplexGL S.L.n} {σ' : Field.absoluteGaloisGroup F →* ComplexGL S.L.n}
    (hC' : IsConfig Θ V 𝒢' s' σ') (h : invariant Θ 𝒢 s σ = invariant Θ 𝒢' s' σ') :
    𝒢 = 𝒢' ∧ ∃ z ∈ center S.L, s = z * s' := by
  simp only [invariant, Prod.mk.injEq] at h
  obtain ⟨hR, hΓ, hr⟩ := h
  exact ⟨le_antisymm (hC.le_of_invariant hconj hC' hR hΓ)
    (hC'.le_of_invariant hconj hC hR.symm hΓ.symm),
    exists_center_of_weightRatio hC.s_mem hC'.s_mem hr⟩

/-! ### A uniform exponent for the elements `s` -/

/-- The automorphisms of the torus recorded in `gammaBar`. -/
abbrev autGroup (Θ : TorusFrame S) (𝒢 : Subgroup (ComplexGL S.L.n × S.W))
    (σ : Field.absoluteGaloisGroup F →* ComplexGL S.L.n) : Subgroup (MulAut Θ.T) :=
  (gammaBar Θ 𝒢 σ).map (MonoidHom.snd _ _)

theorem autGroup_subset :
    (autGroup Θ 𝒢 σ : Set (MulAut Θ.T)) ⊆ Set.range Θ.T.normalizerMonoidHom := by
  intro ω hω
  obtain ⟨x, ⟨u, -, hun, -, hΦ⟩, rfl⟩ := Subgroup.mem_map.1 hω
  exact ⟨⟨u.1, hun⟩, hΦ⟩

theorem mem_autGroup {u : ComplexGL S.L.n × S.W} (hu : u ∈ 𝒢) (hun : u.1 ∈ Θ.N) :
    Θ.T.normalizerMonoidHom ⟨u.1, hun⟩ ∈ autGroup Θ 𝒢 σ :=
  Subgroup.mem_map.2 ⟨(S.projection u.2, Θ.T.normalizerMonoidHom ⟨u.1, hun⟩),
    ⟨u, hu, hun, rfl, rfl⟩, rfl⟩

/-- A fixed power of `s`, depending only on the torus, lies in the centre of `Ĝ`: the product
of the conjugates of `s` under the automorphisms recorded in `gammaBar` differs from a power of
`s` by the centre, commutes with `𝒢`, and so has a power in the identity component of the
centralizer of `𝒢`, which lies in the centre by ellipticity. -/
theorem pow_mem_center (hconj : MatrixMaximalTorusConjugacyStatement) {K : ℕ}
    (hK : ∀ (E : Set (Fin S.L.n × Fin S.L.n)) (m : ℕ), ∀ g ∈ weightEqSet Θ.T Θ.p E,
      g ^ (K * m) ∈ connectedComponentIn (weightEqSet Θ.T Θ.p E) 1)
    (hC : IsConfig Θ V 𝒢 s σ) :
    s ^ (K * (Nat.card (Set.range Θ.T.normalizerMonoidHom)).factorial) ∈ center S.L := by
  classical
  have hΩ := Θ.torus.finite_range_normalizerMonoidHom
  have hAfin : (autGroup Θ 𝒢 σ : Set (MulAut Θ.T)).Finite := hΩ.subset autGroup_subset
  have : Finite (autGroup Θ 𝒢 σ) := hAfin.to_subtype
  let : Fintype (autGroup Θ 𝒢 σ) := Fintype.ofFinite _
  set s' : Θ.T := ⟨s, hC.s_mem⟩ with hs'
  set Nm : Θ.T := ∏ ω : autGroup Θ 𝒢 σ, (ω : MulAut Θ.T) s' with hNm
  set c := Fintype.card (autGroup Θ 𝒢 σ) with hc
  let C' : Subgroup Θ.T := (center S.L).comap Θ.T.subtype
  have hfac : ∀ ω : autGroup Θ 𝒢 σ, (ω : MulAut Θ.T) s' * s'⁻¹ ∈ C' := by
    rintro ⟨ω, hω⟩
    obtain ⟨x, ⟨u, hu, hun, -, hΦ⟩, rfl⟩ := Subgroup.mem_map.1 hω
    have e : ((x.2 s' * s'⁻¹ : Θ.T) : ComplexGL S.L.n) = (s * u.1 * s⁻¹ * u.1⁻¹)⁻¹ := by
      rw [← hΦ]
      show u.1 * s * u.1⁻¹ * s⁻¹ = (s * u.1 * s⁻¹ * u.1⁻¹)⁻¹
      group
    show ((x.2 s' * s'⁻¹ : Θ.T) : ComplexGL S.L.n) ∈ center S.L
    rw [e]
    exact (center S.L).inv_mem (hC.cocycle u hu)
  have hNmc : Nm * (s' ^ c)⁻¹ ∈ C' := by
    have e : Nm * (s' ^ c)⁻¹ = ∏ ω : autGroup Θ 𝒢 σ, ((ω : MulAut Θ.T) s' * s'⁻¹) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, inv_pow]
    rw [e]
    exact Subgroup.prod_mem C' fun ω _ => hfac ω
  have hcomm : ∀ u ∈ 𝒢, Commute u.1 (Nm : ComplexGL S.L.n) := by
    intro u hu
    obtain ⟨h, hh, hn⟩ := hC.exists_normalizer hconj hu
    have hω := mem_autGroup (σ := σ) (𝒢.mul_mem (Subgroup.mem_comap.1 hh) hu) hn
    have hfix : Θ.T.normalizerMonoidHom ⟨h * u.1, hn⟩ Nm = Nm := by
      rw [hNm, map_prod]
      exact Fintype.prod_equiv (Equiv.mulLeft ⟨_, hω⟩) _ _ fun ω => rfl
    have hfix' : h * u.1 * (Nm : ComplexGL S.L.n) * (h * u.1)⁻¹ = Nm :=
      congrArg Subtype.val hfix
    have h3 : Commute (h * u.1) (Nm : ComplexGL S.L.n) := by
      show h * u.1 * (Nm : ComplexGL S.L.n) = Nm * (h * u.1)
      calc h * u.1 * (Nm : ComplexGL S.L.n)
          = h * u.1 * (Nm : ComplexGL S.L.n) * (h * u.1)⁻¹ * (h * u.1) := by group
        _ = Nm * (h * u.1) := by rw [hfix']
    have hcs : Commute h (Nm : ComplexGL S.L.n) := by
      have e : (Nm : ComplexGL S.L.n) =
          ((Nm * (s' ^ c)⁻¹ : Θ.T) : ComplexGL S.L.n) * s ^ c := by
        rw [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow]
        show (Nm : ComplexGL S.L.n) = Nm * (s ^ c)⁻¹ * s ^ c
        group
      rw [e]
      refine Commute.mul_right ?_ (Commute.pow_right ?_ _)
      · exact Subgroup.mem_centralizer_iff.1 (Subgroup.mem_inf.1 hNmc).2 h (hC.dualOf_le hh)
      · exact (hC.mem_cent hh).symm
    have h5 := hcs.inv_left.mul_left h3
    rwa [inv_mul_cancel_left] at h5
  let E : Set (Fin S.L.n × Fin S.L.n) :=
    {ij | ∃ u ∈ 𝒢, (Θ.p * u.1 * Θ.p⁻¹).val ij.1 ij.2 ≠ 0}
  have hsub : weightEqSet Θ.T Θ.p E ⊆ {h | h ∈ dualOf 𝒢 ∧ ∀ u ∈ 𝒢,
      MonoidHom.inl (ComplexGL S.L.n) S.W h * u = u * MonoidHom.inl (ComplexGL S.L.n) S.W h} := by
    rintro t ⟨ht, hw⟩
    refine ⟨hC.T_le ht, fun u hu => ?_⟩
    have h1 : u.1 * t = t * u.1 :=
      (Θ.torus.commute_iff ht u.1).2 fun i j hij => hw (i, j) ⟨u, hu, hij⟩
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_mul, MonoidHom.inl_apply]
      exact h1.symm
    · simp
  have hNmW : (Nm : ComplexGL S.L.n) ∈ weightEqSet Θ.T Θ.p E := by
    refine ⟨Nm.2, ?_⟩
    rintro ⟨i, j⟩ ⟨u, hu, hij⟩
    exact (Θ.torus.commute_iff Nm.2 u.1).1 (hcomm u hu) i j hij
  have hNmK : Nm ^ K ∈ C' := by
    have h1 := hK E 1 _ hNmW
    rw [mul_one] at h1
    have h2 := hC.elliptic (connectedComponentIn_mono 1 hsub h1)
    show ((Nm ^ K : Θ.T) : ComplexGL S.L.n) ∈ center S.L
    rw [Subgroup.coe_pow]
    exact h2
  have hsA : s' ^ (c * K) ∈ C' := by
    have e : s' ^ (c * K) = ((Nm * (s' ^ c)⁻¹)⁻¹) ^ K * Nm ^ K := by
      rw [← mul_pow, pow_mul]
      congr 1
      group
    rw [e]
    exact C'.mul_mem (C'.pow_mem (C'.inv_mem hNmc) K) hNmK
  have hcard : c ∣ (Nat.card (Set.range Θ.T.normalizerMonoidHom)).factorial := by
    refine Nat.dvd_factorial Fintype.card_pos ?_
    rw [hc, Fintype.card_eq_nat_card]
    exact Nat.card_mono hΩ autGroup_subset
  obtain ⟨q, hq⟩ := hcard
  have hfinal : s' ^ (K * (Nat.card (Set.range Θ.T.normalizerMonoidHom)).factorial) ∈ C' := by
    rw [hq, show K * (c * q) = c * K * q by ring, pow_mul]
    exact C'.pow_mem hsA q
  have e : s ^ (K * (Nat.card (Set.range Θ.T.normalizerMonoidHom)).factorial) =
      ((s' ^ (K * (Nat.card (Set.range Θ.T.normalizerMonoidHom)).factorial) : Θ.T) :
        ComplexGL S.L.n) := by
    rw [Subgroup.coe_pow]
  rw [e]
  exact hfinal

theorem weightRatio_pow (hs : s ∈ Θ.T) {M : ℕ} (hM : s ^ M ∈ center S.L)
    (ij : supportPairs Θ) : weightRatio Θ s ij ^ M = 1 := by
  obtain ⟨⟨i, j⟩, g, hg, hij⟩ := ij
  have h1 : g * s ^ M = s ^ M * g :=
    Subgroup.mem_centralizer_iff.1 (Subgroup.mem_inf.1 hM).2 g hg
  have h2 := (Θ.torus.commute_iff (Θ.T.pow_mem hs M) g).1 h1 i j hij
  rw [Θ.torus.weight_pow hs, Θ.torus.weight_pow hs] at h2
  simp only [weightRatio, div_pow, h2]
  exact div_self (pow_ne_zero _ (Θ.torus.weight_ne_zero hs j))

/-! ### The Galois part of `gammaBar` -/

/-- The Galois elements recorded in `gammaBar` with trivial automorphism of the torus. -/
abbrev galoisKernel (Θ : TorusFrame S) (𝒢 : Subgroup (ComplexGL S.L.n × S.W))
    (σ : Field.absoluteGaloisGroup F →* ComplexGL S.L.n) :
    Subgroup (Field.absoluteGaloisGroup F) :=
  (gammaBar Θ 𝒢 σ).comap (MonoidHom.inl (Field.absoluteGaloisGroup F) (MulAut Θ.T))

theorem mem_gammaBar_of_eq {x y : Field.absoluteGaloisGroup F × MulAut Θ.T}
    (hx : x ∈ gammaBar Θ 𝒢 σ) (h1 : σ x.1 = σ y.1) (h2 : x.2 = y.2) : y ∈ gammaBar Θ 𝒢 σ := by
  obtain ⟨u, hu, hun, hσ, hΦ⟩ := hx
  exact ⟨u, hu, hun, hσ.trans h1, hΦ.trans h2⟩

theorem snd_mem_range {x : Field.absoluteGaloisGroup F × MulAut Θ.T}
    (hx : x ∈ gammaBar Θ 𝒢 σ) : x.2 ∈ Set.range Θ.T.normalizerMonoidHom := by
  obtain ⟨u, -, hun, -, hΦ⟩ := hx
  exact ⟨_, hΦ⟩

theorem ker_le_galoisKernel : σ.ker ≤ galoisKernel Θ 𝒢 σ := by
  intro τ hτ
  refine Subgroup.mem_comap.2 ⟨1, 𝒢.one_mem, Θ.N.one_mem, ?_, ?_⟩
  · simp [MonoidHom.mem_ker.1 hτ]
  · show Θ.T.normalizerMonoidHom 1 = 1
    exact map_one _

theorem mem_galoisKernel_of {γ γ' : Field.absoluteGaloisGroup F} {ω : MulAut Θ.T}
    (h : (γ, ω) ∈ gammaBar Θ 𝒢 σ) (h' : (γ', ω) ∈ gammaBar Θ 𝒢 σ) :
    γ⁻¹ * γ' ∈ galoisKernel Θ 𝒢 σ := by
  have h1 := (gammaBar Θ 𝒢 σ).mul_mem ((gammaBar Θ 𝒢 σ).inv_mem h) h'
  refine Subgroup.mem_comap.2 ?_
  convert h1 using 1
  ext <;> simp

theorem mem_of_mem_galoisKernel {γ γ' : Field.absoluteGaloisGroup F} {ω : MulAut Θ.T}
    (h : (γ, ω) ∈ gammaBar Θ 𝒢 σ) (hk : γ⁻¹ * γ' ∈ galoisKernel Θ 𝒢 σ) :
    (γ', ω) ∈ gammaBar Θ 𝒢 σ := by
  have h1 := (gammaBar Θ 𝒢 σ).mul_mem h (Subgroup.mem_comap.1 hk)
  convert h1 using 1
  ext <;> simp

theorem exists_isOpen_le_ker (hC : IsConfig Θ V 𝒢 s σ) :
    ∃ U : Subgroup (Field.absoluteGaloisGroup F),
      IsOpen (U : Set (Field.absoluteGaloisGroup F)) ∧ U ≤ σ.ker :=
  Elliptic.exists_openSubgroup_le_ker (Elliptic.galois_hasSmallOpenSubgroups F) σ hC.continuous

theorem isOpen_galoisKernel (hC : IsConfig Θ V 𝒢 s σ) :
    IsOpen (galoisKernel Θ 𝒢 σ : Set (Field.absoluteGaloisGroup F)) := by
  obtain ⟨U, hU, hle⟩ := hC.exists_isOpen_le_ker
  exact Subgroup.isOpen_mono (hle.trans ker_le_galoisKernel) hU

theorem exists_mem_gammaBar (hconj : MatrixMaximalTorusConjugacyStatement)
    (hC : IsConfig Θ V 𝒢 s σ) (γ : Field.absoluteGaloisGroup F) :
    ∃ ω, (γ, ω) ∈ gammaBar Θ 𝒢 σ := by
  obtain ⟨U, hU, hle⟩ := hC.exists_isOpen_le_ker
  have hcont : Continuous fun x : Field.absoluteGaloisGroup F => γ⁻¹ * x :=
    continuous_const.mul continuous_id
  obtain ⟨w, hw⟩ := S.dense.exists_mem_open (hU.preimage hcont) ⟨γ, by simp [U.one_mem]⟩
  obtain ⟨g, hg⟩ := hC.split w
  obtain ⟨h, -, hn, hm⟩ := hC.mem_gammaBar_of hconj hg
  refine ⟨_, mem_gammaBar_of_eq hm ?_ rfl⟩
  have h1 := hle hw
  rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at h1
  exact h1.symm

theorem normal_galoisKernel (hconj : MatrixMaximalTorusConjugacyStatement)
    (hC : IsConfig Θ V 𝒢 s σ) : (galoisKernel Θ 𝒢 σ).Normal := by
  refine ⟨fun τ hτ γ => ?_⟩
  obtain ⟨ω, hω⟩ := hC.exists_mem_gammaBar hconj γ
  have h1 := (gammaBar Θ 𝒢 σ).mul_mem ((gammaBar Θ 𝒢 σ).mul_mem hω (Subgroup.mem_comap.1 hτ))
    ((gammaBar Θ 𝒢 σ).inv_mem hω)
  refine Subgroup.mem_comap.2 ?_
  convert h1 using 1
  ext <;> simp

theorem inertia_le (hD : DenseInertiaOutside S V) (hC : IsConfig Θ V 𝒢 s σ) (v : FinitePlace F)
    (hv : (Sum.inr v : Place F) ∉ V) :
    (inertia v).map (S.G.localization (.inr v)).closure.res.toMonoidHom ≤
      galoisKernel Θ 𝒢 σ := by
  rw [Subgroup.map_le_iff_le_comap]
  intro τ hτ
  have hcl : IsClosed ((S.G.localization (.inr v)).closure.res ⁻¹'
      (galoisKernel Θ 𝒢 σ : Set (Field.absoluteGaloisGroup F))) :=
    (Subgroup.isClosed_of_isOpen _ hC.isOpen_galoisKernel).preimage (map_continuous _)
  refine hD.subset_of_isClosed hv hcl (fun w hw => ?_) hτ
  rw [Set.mem_preimage, ← S.commutes]
  obtain ⟨g, hg, hgc⟩ := hC.unramified v hv w hw
  have hgT : ∀ t ∈ Θ.T, g * t * g⁻¹ = t := fun t ht => hgc t (hC.T_le ht)
  exact Subgroup.mem_comap.2 ⟨(g, S.localization (.inr v) w), hg, Θ.mem_N_of_centralizes hgT,
    rfl, Θ.normalizerMonoidHom_eq_one hgT⟩

theorem exists_injective (hconj : MatrixMaximalTorusConjugacyStatement)
    (hC : IsConfig Θ V 𝒢 s σ) :
    ∃ f : Field.absoluteGaloisGroup F ⧸ galoisKernel Θ 𝒢 σ →
      Set.range Θ.T.normalizerMonoidHom, Function.Injective f := by
  choose ω hω using hC.exists_mem_gammaBar hconj
  refine ⟨fun q => ⟨ω q.out, snd_mem_range (hω q.out)⟩, fun q q' hqq => ?_⟩
  have e : ω q.out = ω q'.out := congrArg Subtype.val hqq
  have h' : (q'.out, ω q.out) ∈ gammaBar Θ 𝒢 σ := by
    rw [e]
    exact hω _
  rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q', QuotientGroup.eq]
  exact mem_galoisKernel_of (hω q.out) h'

theorem index_le (hconj : MatrixMaximalTorusConjugacyStatement) (hC : IsConfig Θ V 𝒢 s σ) :
    (galoisKernel Θ 𝒢 σ).index ≤ Nat.card (Set.range Θ.T.normalizerMonoidHom) := by
  obtain ⟨f, hf⟩ := hC.exists_injective hconj
  have : Finite (Set.range Θ.T.normalizerMonoidHom) :=
    Θ.torus.finite_range_normalizerMonoidHom.to_subtype
  exact Nat.card_le_card_of_injective f hf

theorem finite_quotient (hconj : MatrixMaximalTorusConjugacyStatement)
    (hC : IsConfig Θ V 𝒢 s σ) :
    Finite (Field.absoluteGaloisGroup F ⧸ galoisKernel Θ 𝒢 σ) := by
  obtain ⟨f, hf⟩ := hC.exists_injective hconj
  have : Finite (Set.range Θ.T.normalizerMonoidHom) :=
    Θ.torus.finite_range_normalizerMonoidHom.to_subtype
  exact Finite.of_injective f hf

end IsConfig

theorem finite_weightRatio (Θ : TorusFrame S) {M : ℕ} (hM : 0 < M) :
    {f : supportPairs Θ → ℂ | ∀ ij, f ij ^ M = 1}.Finite := by
  have hroots : {z : ℂ | z ^ M = 1}.Finite :=
    (Polynomial.nthRoots M (1 : ℂ)).toFinset.finite_toSet.subset fun z hz =>
      Multiset.mem_toFinset.2 ((Polynomial.mem_nthRoots hM).2 hz)
  have e : {f : supportPairs Θ → ℂ | ∀ ij, f ij ^ M = 1} =
      Set.pi Set.univ (fun _ => {z : ℂ | z ^ M = 1}) := by
    ext f
    simp
  rw [e]
  exact Set.Finite.pi fun _ => hroots

/-- Only finitely many subgroups `gammaBar` arise from configurations: each is determined by
the open normal subgroup `galoisKernel` of bounded index, unramified outside `V`, together with
a subset of the finite set `(Gal ⧸ galoisKernel) × Ω`. -/
theorem finite_gammaBar (hconj : MatrixMaximalTorusConjugacyStatement)
    (hHM : UnramifiedOpenSubgroupsFiniteStatement) {V : Finset (Place F)}
    (hD : DenseInertiaOutside S V) (Θ : TorusFrame S) :
    {Γ | ∃ 𝒢 s σ, IsConfig Θ V 𝒢 s σ ∧ gammaBar Θ 𝒢 σ = Γ}.Finite := by
  classical
  have hΩ := Θ.torus.finite_range_normalizerMonoidHom
  let b := fun v : FinitePlace F => (S.G.localization (.inr v)).closure
  let 𝒰 := {U : Subgroup (Field.absoluteGaloisGroup F) |
    IsOpen (U : Set (Field.absoluteGaloisGroup F)) ∧ U.Normal ∧
      U.index ≤ Nat.card (Set.range Θ.T.normalizerMonoidHom) ∧
      ∀ v : FinitePlace F, (Sum.inr v : Place F) ∉ V → (inertia v).map (b v).res.toMonoidHom ≤ U}
  have h𝒰 : 𝒰.Finite := hHM F b V _
  let 𝒰' := {U | U ∈ 𝒰 ∧ Finite (Field.absoluteGaloisGroup F ⧸ U)}
  let X : Set (Set (Field.absoluteGaloisGroup F × MulAut Θ.T)) :=
    ⋃ U ∈ 𝒰', (fun B : Set ((Field.absoluteGaloisGroup F ⧸ U) × MulAut Θ.T) =>
      Prod.map (QuotientGroup.mk : Field.absoluteGaloisGroup F → _ ⧸ U) id ⁻¹' B) ''
        {B | B ⊆ Set.univ ×ˢ Set.range Θ.T.normalizerMonoidHom}
  have hX : X.Finite := by
    refine Set.Finite.biUnion (h𝒰.subset fun U hU => hU.1) fun U hU => ?_
    have : Finite (Field.absoluteGaloisGroup F ⧸ U) := hU.2
    exact ((Set.finite_univ.prod hΩ).finite_subsets).image _
  refine (hX.preimage SetLike.coe_injective.injOn).subset ?_
  rintro _ ⟨𝒢, s, σ, hC, rfl⟩
  have := hC.finite_quotient hconj
  refine Set.mem_biUnion (x := IsConfig.galoisKernel Θ 𝒢 σ)
    ⟨⟨hC.isOpen_galoisKernel, hC.normal_galoisKernel hconj, hC.index_le hconj,
      fun v hv => hC.inertia_le hD v hv⟩, inferInstance⟩ ?_
  refine ⟨{y | ∃ x ∈ gammaBar Θ 𝒢 σ, (QuotientGroup.mk x.1, x.2) = y}, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨Set.mem_univ _, IsConfig.snd_mem_range hx⟩
  · refine Set.ext fun x => ⟨fun ⟨y, hy, hxy⟩ => ?_, fun hx => ⟨x, hx, rfl⟩⟩
    have h1 : (QuotientGroup.mk y.1 : _ ⧸ IsConfig.galoisKernel Θ 𝒢 σ) = QuotientGroup.mk x.1 := by
      have h := congrArg Prod.fst hxy
      exact h
    have h2 : y.2 = x.2 := by
      have h := congrArg Prod.snd hxy
      exact h
    rw [QuotientGroup.eq] at h1
    have h3 := IsConfig.mem_of_mem_galoisKernel (γ := y.1) (ω := y.2) hy h1
    rw [h2] at h3
    exact h3

/-- Configurations around a fixed torus have only finitely many invariants. -/
theorem finite_invariants (hconj : MatrixMaximalTorusConjugacyStatement)
    (hHM : UnramifiedOpenSubgroupsFiniteStatement) {V : Finset (Place F)}
    (hD : DenseInertiaOutside S V) (Θ : TorusFrame S) :
    {x | ∃ 𝒢 s σ, IsConfig Θ V 𝒢 s σ ∧ invariant Θ 𝒢 s σ = x}.Finite := by
  obtain ⟨K, hK0, hK⟩ := Θ.torus.exists_pow_mem_connectedComponentIn_uniform
  have hM : 0 < K * (Nat.card (Set.range Θ.T.normalizerMonoidHom)).factorial :=
    Nat.mul_pos hK0 (Nat.factorial_pos _)
  refine (Set.finite_univ.prod ((finite_gammaBar hconj hHM hD Θ).prod
    (finite_weightRatio Θ hM))).subset ?_
  rintro _ ⟨𝒢, s, σ, hC, rfl⟩
  exact ⟨Set.mem_univ _, ⟨𝒢, s, σ, hC, rfl⟩,
    fun ij => IsConfig.weightRatio_pow hC.s_mem (hC.pow_mem_center hconj hK) ij⟩

end Langlands.Stabilization.Ordinary.EllipticTorus
