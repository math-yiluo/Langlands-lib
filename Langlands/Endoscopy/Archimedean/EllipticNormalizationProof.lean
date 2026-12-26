import Langlands.Endoscopy.Archimedean.EllipticNormalization
import Langlands.Endoscopy.Archimedean.EllipticTwistSeparationProof
import Langlands.Endoscopy.Archimedean.HeightInductionProof

/-! # Preservation of ellipticity and removal of the fixed split character -/

noncomputable section
open Langlands.RealReductive Langlands.Archimedean
open scoped InnerProductSpace

namespace Langlands.Endoscopy.Archimedean

universe u v w d

variable {G : Type u} {X : Type v} [Group G] [TopologicalSpace G]
  {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {B : TwistedSpace G X} {ω : G →* ℂ} {n : ℕ}
  {P P₀ : ParabolicPair R} {p : NormalizerLift.{u,v,w} B ω}

namespace NormalizerLift

section Twist
variable (h : P.leviSubgroup = p.levi) (H : Height B n) (z : PW.imaginary n)

private abbrev twistLevi : HilbertRepresentation.{u,w} P.leviSubgroup where
  Space := p.rep.Space
  action := (p.modifyRep (H.twist ω z)).action.comp (Subgroup.inclusion h.le)
  continuous_action := ((p.twist H z).onLevi P h).continuous_action

local notation "σ" => onLevi p P h
local notation "τ" => twistLevi h H z

private theorem twist_action (g : P.leviSubgroup) (x : p.rep.Space) :
    (τ).action g x = H.character z g • (σ).action g x := rfl

private theorem twist_unitary (hu : (σ).IsUnitary) : (τ).IsUnitary := by
  intro g x y
  have hn : ‖H.character z (g : G)‖ = 1 := Height.exponential_norm z (H.real_group g)
  rw [twist_action, twist_action, inner_smul_left, inner_smul_right, ← mul_assoc,
    mul_comm _ (H.character _ _), Complex.mul_conj, Complex.normSq_eq_norm_sq, hn, hu]
  simp

private theorem twist_zero (g : P.leviGroup.zeroGroup) (x : p.rep.Space) :
    (τ).action g x = (σ).action g x := by
  have hg : (g.val : G) ∈ P.zeroLeviSubgroup := ⟨g.val.property, g.property⟩
  rw [twist_action, H.character_eq_one_of_mem_zeroGroup z (P.zeroLeviSubgroup_le_zeroGroup hg),
    one_smul]

private theorem twist_compact (k : P.leviGroup.maximalCompact) (x : p.rep.Space) :
    (τ).action k x = (σ).action k x :=
  twist_zero h H z ⟨k, P.leviGroup.maximalCompact_le_zeroGroup k.property⟩ x

private theorem twist_admissible (ha : IsAdmissibleLC (σ).action P.leviGroup.maximalCompact) :
    IsAdmissibleLC (τ).action P.leviGroup.maximalCompact := by
  intro d ρ hc
  have he : intertwiners (τ).action P.leviGroup.maximalCompact d ρ =
      intertwiners (σ).action P.leviGroup.maximalCompact d ρ := by
    ext T
    exact forall_congr' fun k => forall_congr' fun x => by rw [twist_compact h H z k]
  change FiniteDimensional ℂ (intertwiners (τ).action P.leviGroup.maximalCompact d ρ)
  rw [he]
  exact ha d ρ hc

private theorem twist_finite (v : p.rep.Space) :
    v ∈ kFiniteVectors (linearRepresentation (τ).action) P.leviGroup.maximalCompact ↔
    v ∈ kFiniteVectors (linearRepresentation (σ).action) P.leviGroup.maximalCompact := by
  rw [mem_kFiniteVectors_iff, mem_kFiniteVectors_iff]
  have he : (fun k : P.leviGroup.maximalCompact => linearRepresentation (τ).action k.val v) =
      fun k : P.leviGroup.maximalCompact => linearRepresentation (σ).action k.val v :=
    funext fun k => twist_compact h H z k v
  rw [he]

private theorem twist_discrete (hu : (τ).IsUnitary)
    (hd : P.leviGroup.IsIrreducibleDiscreteSeries σ) :
    P.leviGroup.IsIrreducibleDiscreteSeries τ := by
  obtain ⟨⟨hne, hirr⟩, ha, m, b, μ, hm, -, hl⟩ := hd
  refine ⟨⟨hne, ?_⟩, twist_admissible h H z ha, m, b, μ, hm, fun g => hu g, ?_⟩
  · intro W hw hi
    apply hirr W hw
    intro g x hx
    have hg := W.smul_mem (H.character z (g : G)⁻¹) (hi g x hx)
    rw [twist_action, smul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul] at hg
    exact hg
  · intro v hv w hw
    have he : (fun g : P.leviGroup.zeroGroup => ⟪v, (τ).action g.val w⟫_ℂ) =
        fun g : P.leviGroup.zeroGroup => ⟪v, (σ).action g.val w⟫_ℂ := by
      funext g
      rw [twist_zero h H z g]
    rw [he]
    exact hl v ((twist_finite h H z v).mp hv) w ((twist_finite h H z w).mp hw)

private theorem twist_stabilizer :
    weylStabilizer P.leviSubgroup τ = weylStabilizer P.leviSubgroup σ := by
  ext c
  unfold weylStabilizer
  refine exists_congr fun g => exists_congr fun e => exists_congr fun U =>
    and_congr_right fun _ => and_congr_right fun he => ?_
  refine forall_congr' fun a => forall_congr' fun x => ?_
  have hχ : H.character z (e a) = H.character z a := (H.twist ω z).char_conj (he a)
  rw [twist_action, twist_action, map_smul, hχ,
    smul_right_inj (show H.character z a ≠ 0 from (H.twist ω z).char_ne_zero a)]

private theorem twist_restrict : (τ).restrictToZeroLevi P = (σ).restrictToZeroLevi P := by
  dsimp only [HilbertRepresentation.restrictToZeroLevi]
  erw [HilbertRepresentation.mk.injEq]
  refine ⟨rfl, HEq.rfl, HEq.rfl, heq_of_eq ?_⟩
  ext g x
  exact twist_zero h H z ⟨⟨g, g.property.1⟩, g.property.2⟩ x

private theorem twist_commutant (ν : P.ComplexDual)
    (s t : HilbertRepresentation.{u,w} P.zeroLeviSubgroup) (hst : t = s) :
    Nonempty (commutingOperators (P.normalizedInduction t (ν + H.shift z P)) ≃ₗ[ℂ]
      commutingOperators (P.normalizedInduction s ν)) := by
  subst t
  exact commutingOperators_equiv (Height.compare s ν (H.shift z P)) (H.character z)
    (H.compare_action z s ν)

private theorem twist_full {ν : P.ComplexDual} (hf : FullCommutant P σ ν) :
    FullCommutant P τ (ν + H.shift z P) := by
  unfold FullCommutant
  rw [twist_stabilizer h H z]
  obtain ⟨hfin, ⟨b⟩⟩ := hf
  obtain ⟨e⟩ := twist_commutant H z ν _ _ (twist_restrict h H z)
  exact ⟨hfin, ⟨b.map e.symm⟩⟩

end Twist

theorem IsElliptic.phase (hp : p.IsElliptic P₀) (a : Circle) :
    (p.phase a).IsElliptic P₀ :=
  ⟨hp.1, (phase_essential_iff p a).mpr hp.2.1, hp.2.2⟩

theorem IsElliptic.twist (hp : p.IsElliptic P₀) (H : Height B n) (z : PW.imaginary n) :
    (p.twist H z).IsElliptic P₀ := by
  obtain ⟨h₀, he, P, h, ν, hm, hr, hu, hd, hn, ha, hf⟩ := hp
  have ht := twist_unitary h H z hu
  refine ⟨h₀, (p.modify_essential_iff (H.twist ω z) (H.twist_norm ω z)).mpr he,
    P, h, ν + H.shift z P, hm, hr, ht, twist_discrete h H z ht hd,
    ?_, ?_, twist_full h H z hf⟩
  · intro Y
    have h1 : ‖Complex.exp (H.shift z P Y)‖ = 1 :=
      Height.exponential_norm z (H.real_group (P.splitPartExp Y))
    rw [Complex.norm_exp, Real.exp_eq_one_iff] at h1
    change (ν Y + H.shift z P Y).re = 0
    rw [Complex.add_re, hn, h1, zero_add]
  · intro Y x
    change H.character z (P.splitPartExp Y) • (p.onLevi P h).action (P.splitPartExp Y) x =
      Complex.exp (ν Y + H.shift z P Y) • x
    erw [ha, smul_smul, Complex.exp_add, mul_comm]
    rfl

section Split

/-- A closed additive graph with one point over each input is a real-linear graph.
Only rational homogeneity of the additive map is used before taking the closure. -/
private theorem linear_graph {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousSMul ℝ E] [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [ContinuousSMul ℝ F] (s : E → F → Prop)
    (he : ∀ x, ∃! y, s x y)
    (ha : ∀ x y x' y', s x y → s x' y' → s (x + x') (y + y'))
    (hc : IsClosed {a : E × F | s a.1 a.2}) :
    ∃ L : E →ₗ[ℝ] F, ∀ x y, s x y ↔ L x = y := by
  choose f hf using fun x => (he x).exists
  have add (x x' : E) : f (x + x') = f x + f x' :=
    (he _).unique (hf _) (ha _ _ _ _ (hf _) (hf _))
  let g : E →+ F := {
    toFun := f
    map_zero' := by simpa using (add 0 0).symm
    map_add' := add }
  have hom (r : ℝ) (x : E) : g (r • x) = r • g x := by
    apply (he _).unique (hf _)
    refine Rat.denseRange_cast.induction_on (p := fun a : ℝ => s (a • x) (a • g x)) r ?_ ?_
    · exact hc.preimage (show Continuous (fun a : ℝ => (a • x, a • g x)) by fun_prop)
    · intro q
      rw [← map_ratCast_smul g ℝ ℝ q x]
      exact hf _
  refine ⟨{ g with map_smul' := hom }, fun x y => ⟨fun h => (he x).unique (hf x) h, ?_⟩⟩
  rintro rfl
  exact hf _

private def realVector (x : Fin n → ℝ) : PW.Parameter n :=
  WithLp.toLp 2 fun i => (x i : ℂ)

private theorem split_log (H : Height B n) (hh : H.SplitCoordinates R)
    (hr : p.Regular P) (hc : Continuous (B.ad p.point)) :
    ∃ L : (Fin n → ℝ) →ₗ[ℝ] P.splitPart, ∀ x Y,
      (B.ad p.point (P.splitPartExp Y) = (P.splitPartExp Y : G) ∧
       H.group (P.splitPartExp Y) = realVector x) ↔ L x = Y := by
  let : T2Space G := R.t2Space
  let a (Y : P.splitPart) : G := P.splitPartExp Y
  have ac : Continuous a := continuous_subtype_val.comp P.continuous_splitPartExp
  have mem (Y : P.splitPart) (e : B.ad p.point (a Y) = a Y) : a Y ∈ fixedSplit R B := by
    change a Y ∈ (fixedSplit R B : Set G)
    rw [← hr]
    exact ⟨⟨Y, rfl⟩, e⟩
  apply linear_graph (fun x Y => B.ad p.point (a Y) = a Y ∧ H.group (a Y) = realVector x)
  · intro x
    have hx : PW.realPart (realVector x) = realVector x := by
      ext i : 1
      simp [realVector, PW.realPart]
    obtain ⟨g, hg, hge⟩ := hh.2.2 hx
    rw [← hr] at hg
    obtain ⟨⟨Y, rfl⟩, hy⟩ := hg
    refine ⟨Y, ⟨hy, hge⟩, ?_⟩
    rintro Z ⟨hz, he⟩
    have h : P.splitPartExp Z = P.splitPartExp Y :=
      Subtype.ext (hh.2.1 (mem Z hz) (mem Y hy) (he.trans hge.symm))
    simpa only [P.splitCoord_splitPartExp] using congrArg P.splitCoord h
  · rintro x Y x' Z ⟨hy, ey⟩ ⟨hz, ez⟩
    have ha : a (Y + Z) = a Y * a Z := congrArg Subtype.val (P.splitPartExp_add Y Z)
    rw [ha, map_mul, hy, hz, H.mul, ey, ez]
    refine ⟨rfl, ?_⟩
    ext i : 1
    simp [realVector]
  · have cv : Continuous (realVector (n := n)) := by
      unfold realVector
      fun_prop
    exact (isClosed_eq (hc.comp (ac.comp continuous_snd)) (ac.comp continuous_snd)).inter
      (isClosed_eq (H.continuous.comp (ac.comp continuous_snd)) (cv.comp continuous_fst))

private theorem split_exponent (H : Height B n) (hh : H.SplitCoordinates R)
    (hr : p.Regular P) (hc : Continuous (B.ad p.point))
    (ν : P.ComplexDual) (hn : ∀ Y, (ν Y).re = 0) :
    ∃ z : PW.imaginary n, ∀ Y, (P.splitPartExp Y : G) ∈ fixedSplit R B →
      H.shift z P Y = ν Y := by
  obtain ⟨L, hL⟩ := split_log H hh hr hc
  let z : PW.imaginary n :=
    ⟨WithLp.toLp 2 (fun i => ν (L (Pi.single i 1))), fun i => hn _⟩
  refine ⟨z, ?_⟩
  intro Y hg
  let x : Fin n → ℝ := fun i => (H.group (P.splitPartExp Y) i).re
  have hx : H.group (P.splitPartExp Y) = realVector x := (H.real_group _).symm
  have hxy := (hL x Y).mp ⟨hg.2.2 p.point, hx⟩
  have hs : ∑ i, x i • (Pi.single i 1 : Fin n → ℝ) = x := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [H.shift_apply, hx]
  calc
    _ = ∑ i, ν (L (x i • Pi.single i 1)) := by
      apply Finset.sum_congr rfl
      intro i _
      change ν (L (Pi.single i 1)) * (x i : ℂ) = _
      rw [map_smul, map_smul, Complex.real_smul, mul_comm]
    _ = ν Y := by rw [← map_sum, ← map_sum, hs, hxy]

theorem IsElliptic.exists_normalizing_twist (hp : p.IsElliptic P₀)
    (H : Height B n) (hh : H.SplitCoordinates R) (hc : Continuous (B.ad p.point)) :
    ∃ z : PW.imaginary n, (p.twist H (-z)).TrivialOnSplit R := by
  obtain ⟨_, _, P, h, ν, _, hr, _, _, hn, ha, _⟩ := hp
  obtain ⟨z, hz⟩ := split_exponent H hh hr hc ν hn
  have log (g : G) (hg : g ∈ fixedSplit R B) : ∃ Y, (P.splitPartExp Y : G) = g := by
    change g ∈ (fixedSplit R B : Set G) at hg
    rw [← hr] at hg
    exact hg.1
  refine ⟨z, ?_, ?_⟩
  · intro g hg
    obtain ⟨Y, rfl⟩ := log g hg
    exact h.le (P.splitPartExp Y).property
  · change ∀ a : p.levi, (a : G) ∈ fixedSplit R B → ∀ x : p.rep.Space,
      H.character (-z : PW.imaginary n) a • p.rep.action a x = x
    intro a hg x
    obtain ⟨Y, hy⟩ := log a hg
    have he : Subgroup.inclusion h.le (P.splitPartExp Y) = a := Subtype.ext hy
    have hact : p.rep.action a x = Complex.exp (ν Y) • x := by
      rw [← he]
      exact ha Y x
    have hchar : H.character (-z : PW.imaginary n) a = Complex.exp (-(ν Y)) := by
      rw [← hy, ← hz Y (hy.symm ▸ hg)]
      change Complex.exp (∑ i, -(z.val i) * H.group (P.splitPartExp Y) i) = _
      simp only [Height.shift_apply, neg_mul, Finset.sum_neg_distrib]
    rw [hact, hchar, smul_smul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_smul]

end Split

end NormalizerLift

theorem ellipticNormalization : EllipticNormalizationStatement.{u,v,w,d} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R P₀ X B ω n H hc hh p hp
  refine ⟨fun a z => (hp.phase a).twist H z, ?_⟩
  obtain ⟨z, hz⟩ := hp.exists_normalizing_twist H hh (hc p.point)
  have hq := hp.twist H (-z)
  have h := (p.twist_laws H).2 (-z) z
  rw [neg_add_cancel] at h
  have e := (h.trans (p.twist_laws H).1).symm
  refine ⟨p.twist H (-z), z, ⟨hq, hz⟩, e, ?_⟩
  intro r t hr he
  exact (hz.twist_conjugate_iff hr.2 hq.nontrivial hh z t).mp (e.symm.trans he)

end Langlands.Endoscopy.Archimedean
