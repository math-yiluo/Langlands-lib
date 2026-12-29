import Langlands.Endoscopy.Tempered.ClassicalDiscriminantSlicesStatement
import Langlands.Endoscopy.Tempered.DiscriminantSlicesProof
import Langlands.Endoscopy.Tempered.EvenPowerFrameProof
import Langlands.Endoscopy.Tempered.UnitaryPowerSlicesProof

/-! # Discriminant comparison in classical matrix representations -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open _root_.Matrix Generic MeasureTheory HarmonicAnalysis Module NormedSpace Filter
open scoped _root_.Topology Matrix.Norms.Elementwise

universe i o k
namespace ClassicalDiscriminantSlices


attribute [local instance] UltrametricMatrix.isUltrametricDist

section
variable {ι E : Type} [Fintype ι] [DecidableEq ι] [NontriviallyNormedField E]
  [IsUltrametricDist E]

private local instance supRing : NormedRing (Matrix ι ι E) :=
  { (Matrix.normedAddCommGroup : NormedAddCommGroup (Matrix ι ι E)),
    (inferInstance : Ring (Matrix ι ι E)) with norm_mul_le := UltrametricMatrix.norm_mul_le }

private local instance supAlgebra {F : Type} [NontriviallyNormedField F] [NormedAlgebra F E] :
    NormedAlgebra F (Matrix ι ι E) :=
  { (inferInstance : Algebra F (Matrix ι ι E)) with norm_smul_le := fun c X => (norm_smul c X).le }

private local instance supComplete [CompleteSpace E] :
    @CompleteSpace (Matrix ι ι E) supRing.toUniformSpace :=
  inferInstanceAs (CompleteSpace (ι → ι → E))
end

attribute [local instance] supRing supAlgebra supComplete

section
variable {F E ι J : Type} [NontriviallyNormedField F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] [CompleteSpace F] [CharZero F]
  [NontriviallyNormedField E] [NormedAlgebra F E] [FiniteDimensional F E]
  [IsUltrametricDist E] [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]

set_option maxHeartbeats 2200000 in
private theorem matrix (G : Subgroup (Matrix ι ι E)ˣ) (Y : Submodule F (Matrix ι ι E))
    [LocallyCompactSpace G] [act : MulAction G Y] [hact : ContinuousSMul G Y]
    [hcomm : SMulCommClass G F Y]
    (P : Y → Prop) (β₀ : LinearMap.BilinForm F Y) (χ : Y → J → F) (dim : ℕ)
    (t : E →ₗ[F] F) (k : J → ℕ) (C : Y → (J → F) →L[F] Y)
    (ha : ∀ (g : G) (y : Y), (g • y).val = g.val.val * y.val * (g⁻¹).val.val)
    (hβ : ∀ y z, β₀ y z = t (trace (y.val * z.val)))
    (hnd : ∀ y, (∀ z, β₀ y z = 0) → y = 0)
    (hbr : ∀ x z : Y, x.val * z.val - z.val * x.val ∈ Y)
    (hrank : ∀ x, P x → finrank F (LinearMap.range
      ((LinearMap.mulLeft F x.val - LinearMap.mulRight F x.val).comp Y.subtype)) = dim)
    (hsq : ∀ [MeasurableSpace G] [BorelSpace G] x, P x → ∀ s : Fˣ, ∃ g : G, g • x = (s ^ 2) • x)
    (hχ : Continuous χ) (hinv : ∀ (g : G) y, χ (g • y) = χ y)
    (hscale : ∀ (u : Fˣ) y z, χ y = χ z → χ (u • y) = χ (u • z))
    (hsum : (∑ j, 2 * k j) = dim)
    (hC : Continuous C) (heq : ∀ (g : G) y v, g • C y v = C (g • y) v)
    (hdeg : ∀ (u : Fˣ) y v, C (u • y) v = C y (fun j => (u : F) ^ k j * v j))
    (hlocal : ∀ x, P x → Function.Injective (C x) ∧
      (∀ᶠ w in 𝓝 x, ∀ z : Y, Commute z.val w.val ↔ z ∈ (C w).range) ∧
      ∃ (D : Y →L[F] Y) (q : Y →L[F] (J → F)),
        (∀ z, (D z).val = x.val * z.val - z.val * x.val) ∧ HasStrictFDerivAt χ q x ∧
        q.range = ⊤ ∧ q.ker = D.range) :
    MatrixDiscriminantData.{i,o,k} G Y P β₀ χ dim := by
  let d := fun x : Y => LinearMap.codRestrict Y
    ((LinearMap.mulLeft F x.val - LinearMap.mulRight F x.val).comp Y.subtype) (hbr x)
  refine ⟨hχ, hinv, d, C, fun _ _ => rfl,
    fun x hx => ⟨(hlocal x hx).1, (hlocal x hx).2.1.self_of_nhds⟩, ?_⟩
  intro mG bG μ _ mY bY _ _ db _ dy e ψ c s I O A D N Δ b β X x he he0 hexp hdy hp
    hD hN hA hs hdim hcount hX hcov hm hw
  let _ : CompleteSpace E := FiniteDimensional.complete F E
  let _ : IsUltrametricDist F := by
    apply IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
    intro x y
    simpa only [← map_add, norm_algebraMap'] using
      IsUltrametricDist.norm_add_le_max (algebraMap F E x) (algebraMap F E y)
  let ρ : G →* Matrix ι ι E := (Units.coeHom _).comp G.subtype
  have hρ : Function.Injective ρ := fun _ _ h => Subtype.ext (Units.ext h)
  let _ : TotallyDisconnectedSpace (Matrix ι ι E) :=
    inferInstanceAs (TotallyDisconnectedSpace (ι → ι → E))
  have hρc : Continuous ρ := Units.continuous_val.comp continuous_subtype_val
  let _ : TotallyDisconnectedSpace G :=
    ⟨isTotallyDisconnected_of_image hρc.continuousOn hρ
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  let T := (c : F) • t.comp (traceLinearMap ι F E)
  have hcyc (z w) : T (z * w) = T (w * z) :=
    congrArg (fun a => (c : F) * t a) (trace_mul_comm z w)
  have ht (y z) : β y z = T (y.val * z.val) := congrArg ((c : F) * ·) (hβ y z)
  have hl (y : Y) (hy : ∀ z, β y z = 0) : y = 0 :=
    hnd y (fun z => (mul_eq_zero.mp (show (c : F) * β₀ y z = 0 from hy z)).resolve_left
      c.ne_zero)
  have hn : β.Nondegenerate :=
    ⟨hl, fun y hy => hl y fun z => by rw [ht, hcyc, ← ht, hy]⟩
  have hfix (r : O) : ∃ g : G, (s ^ 2) • (g • x r) = x r := by
    obtain ⟨g, hg⟩ := hsq _ (hp r) s⁻¹
    refine ⟨g, ?_⟩
    rw [hg, inv_pow, smul_inv_smul]
  refine @discriminantSlices F _ _ _ _ _ _ G _ _ _ _ _ _ mG bG μ _
    Y _ _ _ _ mY bY act hact hcomm (Matrix ι ι E) _ _ _ _ Y.subtypeL ρ T e ψ β d dy
    J _ _ _ _ db _ χ C k s I O A D N Δ b
    Topology.IsEmbedding.subtypeVal hρ he he0 hexp ha hcyc (fun _ _ => rfl) ht hn hdy
    hD hN hA hfix hs (hdim.trans hsum.symm) hcount hχ hinv hscale hX hcov hC heq hdeg ?_
    (fun r => ⟨(hlocal _ (hp r)).1, (hlocal _ (hp r)).2.1⟩) ?_ hm hw
  · intro r
    obtain ⟨D', q, hbr', hq, htop, hk⟩ := (hlocal _ (hp r)).2.2
    have hd : D'.toLinearMap = d (x r) := LinearMap.ext fun z => Subtype.ext (hbr' z)
    exact ⟨q, hq, htop, hk.trans (congrArg LinearMap.range hd)⟩
  · intro r
    have h := hrank _ (hp r)
    change finrank F (LinearMap.range (Y.subtype.comp (d (x r)))) = dim at h
    rw [LinearMap.range_comp, Submodule.finrank_map_subtype_eq] at h
    exact h.trans hdim.symm
end

open EvenOrthogonal in
set_option maxHeartbeats 2000000 in
private theorem even (F : Type) [NontriviallyNormedField F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] [CompleteSpace F] [IsUltrametricDist F] [CharZero F]
    (m : ℕ) (d : Fˣ) :
    letI := evenAdjoint m d
    MatrixDiscriminantData.{i,o,k} (evenPoints m d) (lieSpace m d)
      (fun x => IsNilpotent x.val ∧ x.val ^ (2*m) ≠ 0) (lieTrace m d)
      (evenInvariant (m := m) (d := d)) (2*m*(m+1)) := by
  let _ := evenAdjoint m d
  obtain ⟨hlc, hsc, _, hcont, hcomm, _⟩ := evenAction F m d
  obtain ⟨hχ, hinv, hscale, hsum, C, hC, heq, hdeg, _, hd⟩ := evenPowerFrame F m d
  refine matrix _ _ _ _ _ _ LinearMap.id (evenDegree m) C (fun _ _ => rfl) (fun _ _ => rfl)
    ?_ (fun x z => NilConvergence.comm _ x.property _ z.property)
    (fun x hx => (evenRegularRank F m d x hx.1).2.mpr hx.2) ?_
    hχ hinv hscale hsum hC heq hdeg ?_
  · intro y hy
    exact Subtype.ext (NilConvergence.nondegenerate _ y.property (fun z hz => hy ⟨z, hz⟩))
  · intro _ _ x hx s
    obtain ⟨g, _, hg, _⟩ := (evenOrbit F m d x).2 hx.1 s
    exact ⟨g, hg⟩
  · intro x hx
    obtain ⟨q, hq, _, h⟩ := hd x
    obtain ⟨hi, he, D, hb, ht, hk⟩ := h hx.1 hx.2
    exact ⟨hi, he, D, q, hb, hq, ht, hk⟩

section
variable {F E ι : Type} [NontriviallyNormedField F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] [CompleteSpace F] [CharZero F]
  [NontriviallyNormedField E] [NormedAlgebra F E] [FiniteDimensional F E]
  [IsUltrametricDist E] [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 2800000 in
private theorem powers (G : Subgroup (Matrix ι ι E)ˣ) (Y : Submodule F (Matrix ι ι E))
    [LocallyCompactSpace G] [MulAction G Y] [ContinuousSMul G Y] [SMulCommClass G F Y]
    (P : Y → Prop) (β₀ : LinearMap.BilinForm F Y) {n : ℕ} (t : E →ₗ[F] F)
    (u : Fin n → E) (k : Fin n → ℕ) (dim : ℕ)
    (ha : ∀ (g : G) (y : Y), (g • y).val = g.val.val * y.val * (g⁻¹).val.val)
    (hβ : ∀ y z, β₀ y z = t (trace (y.val * z.val)))
    (hnd : ∀ y, (∀ z, β₀ y z = 0) → y = 0)
    (hbr : ∀ x z : Y, x.val * z.val - z.val * x.val ∈ Y)
    (hrank : ∀ x, P x → finrank F (LinearMap.range
      ((LinearMap.mulLeft F x.val - LinearMap.mulRight F x.val).comp Y.subtype)) = dim)
    (hsq : ∀ [MeasurableSpace G] [BorelSpace G] x, P x → ∀ s : Fˣ, ∃ g : G, g • x = (s ^ 2) • x)
    (hsum : (∑ j, 2 * k j) = dim)
    (B : Y → (Fin n → F) →L[F] Y)
    (hB : ∀ w z, (B w z).val = ∑ j, z j • (u j • w.val ^ k j))
    (hreg : ∀ x, P x → Function.Injective (B x) ∧
      ∀ z : Y, Commute z.val x.val → z ∈ (B x).range) :
    MatrixDiscriminantData.{i,o,k} G Y P β₀
      (fun w j => t (trace (u j • w.val ^ (k j + 1)))) dim := by
  let T := t.comp (traceLinearMap ι F E)
  let U := fun j => u j • (1 : Matrix ι ι E)
  have hu (j : Fin n) (w : Matrix ι ι E) : U j * w = u j • w := by
    unfold U
    rw [Matrix.smul_mul, one_mul]
  have hcen (j : Fin n) (w : Matrix ι ι E) : Commute (U j) w := by
    show U j * w = w * U j
    rw [hu, show U j = u j • (1 : Matrix ι ι E) from rfl, Matrix.mul_smul, mul_one]
  have hcyc (x y) : T (x * y) = T (y * x) := congrArg t (trace_mul_comm x y)
  let ρ : G →* Matrix ι ι E := (Units.coeHom _).comp G.subtype
  let i := Y.subtypeL
  let χ := fun w j => T (U j * i w ^ (k j + 1))
  have hi : Function.Injective i := Subtype.val_injective
  have hcoord (w : Y) (z : Fin n → F) : i (B w z) = ∑ j, z j • (U j * i w ^ k j) := by
    simpa only [hu] using! hB w z
  have hmem (w : Y) (j : Fin n) : U j * i w ^ k j ∈ i.range := by
    refine ⟨B w (Pi.single j 1), (hcoord w (Pi.single j 1)).trans ?_⟩
    rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hl
      simp [Pi.single_eq_of_ne hl]
    · simp
  obtain ⟨C, hc, hC', hlocal⟩ := tracePowerFrame i T U k hi hcyc
    (fun y hy => hnd y (fun z => (hβ y z).trans (hy z))) (fun _ j => hcen j _) hmem
  have hC (w : Y) (z : Fin n → F) : i (C w z) = ∑ j, z j • (U j * i w ^ k j) := hC' w z
  have ha' (g : G) (w : Y) : i (g • w) = ρ g * i w * ρ g⁻¹ := ha g w
  have hcont : Continuous χ := by
    apply continuous_pi
    intro j
    exact T.toContinuousLinearMap.continuous.comp
      (continuous_const.mul (i.continuous.pow (k j + 1)))
  have hconj (g : G) (w : Y) (j : Fin n) (l : ℕ) :
      U j * i (g • w) ^ l = ρ g * (U j * i w ^ l) * ρ g⁻¹ := by
    have hp : (ρ g * i w * ρ g⁻¹) ^ l = ρ g * i w ^ l * ρ g⁻¹ :=
      Units.conj_pow (ρ.toHomUnits g) (i w) l
    rw [ha', hp, ← mul_assoc, ← mul_assoc, (hcen j (ρ g)).eq, mul_assoc (ρ g)]
  have hinv (g : G) (w : Y) : χ (g • w) = χ w := by
    funext j
    unfold χ
    rw [hconj, hcyc, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  have hscale (d : Fˣ) (w z : Y) (h : χ w = χ z) : χ (d • w) = χ (d • z) := by
    funext j
    have hj := congrFun h j
    unfold χ at hj ⊢
    simp only [Units.smul_def, map_smul, smul_pow, mul_smul_comm, hj]
  have heq (g : G) (w : Y) (z : Fin n → F) : g • C w z = C (g • w) z := by
    apply hi
    rw [ha', hC, hC, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [hconj, mul_smul_comm, smul_mul_assoc]
  have hdeg (d : Fˣ) (w : Y) (z : Fin n → F) :
      C (d • w) z = C w (fun j => (d : F) ^ k j * z j) := by
    apply hi
    rw [hC, hC]
    apply Finset.sum_congr rfl
    intro j _
    rw [Units.smul_def, map_smul, smul_pow, mul_smul_comm, smul_smul, mul_comm (z j)]
  have hχ : (fun (w : Y) j => t (trace (u j • w.val ^ (k j + 1)))) = χ := by
    funext w j
    unfold χ
    rw [hu]
    rfl
  rw [hχ]
  refine matrix G Y P β₀ χ dim t k C ha hβ hnd hbr hrank hsq hcont hinv hscale hsum hc heq hdeg ?_
  intro x hx
  have hind : LinearIndependent F (fun j => U j * i x ^ k j) := by
    refine Fintype.linearIndependent_iff.mpr ?_
    intro b hb j
    have hz : b = 0 := by
      apply (hreg x hx).1
      apply hi
      rw [hcoord, hb, map_zero, map_zero]
    rw [hz]
    rfl
  have hspan (z : Y) (hz : Commute (i z) (i x)) :
      i z ∈ Submodule.span F (Set.range (fun j => U j * i x ^ k j)) := by
    obtain ⟨b, rfl⟩ := (hreg x hx).2 z hz
    exact (Submodule.mem_span_range_iff_exists_fun F).mpr ⟨b, (hcoord x b).symm⟩
  obtain ⟨hin, he, D, q, hd, hq, _, ht, hk⟩ := hlocal x
    (fun z => ⟨⟨_, hbr x z⟩, rfl⟩) hind hspan
  exact ⟨hin, he, D, q, hd, hq, ht, hk⟩
end

private theorem degrees (n : ℕ) : (∑ j : Fin (n+1), 2*j.val) = (n+1)*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    ring

end ClassicalDiscriminantSlices
open ClassicalDiscriminantSlices UnitaryRegular QuasiSplitUnitary TraceCartan

set_option maxHeartbeats 2400000 in
theorem classicalDiscriminantSlices : ClassicalDiscriminantSlicesStatement := by
  refine ⟨ClassicalDiscriminantSlices.even, ?_⟩
  intro F _ _ _ _ _ a _ n
  let := LocalGalois.localNormedField F
  let := LocalGalois.localNormedField_complete F
  let := LocalField.FiniteExtension.normedField F (Extension a)
  let := LocalField.FiniteExtension.normedAlgebra F (Extension a)
  let := LocalField.FiniteExtension.ultrametric F (Extension a)
  let := unitaryAdjoint a (n+1)
  obtain ⟨hlc, hsc, _, hcont, hcomm, _⟩ := unitaryAction F a (n+1)
  obtain ⟨B, _, hB, hreg, _⟩ := unitaryPowerSlices.{0,0,0} F a (n+1)
  refine powers (groupOf (conjugation a) (n+1)) (lieSpace a (n+1)) _ (lieTrace a (n+1))
    ((2 : F)⁻¹ • Algebra.trace F (Extension a)) (fun j : Fin (n+1) => unitaryPowerWeight a j.val)
    Fin.val ((n+1)*n) (fun _ _ => rfl) ?_ ?_
    (fun y z => NilConvergence.comm _ y.property _ z.property) ?_ ?_ (degrees n) B hB ?_
  · intro y z
    exact div_eq_inv_mul _ _
  · intro y hy
    exact Subtype.ext (NilConvergence.nondegenerate _ y.property (fun z hz => hy ⟨z, hz⟩))
  · intro x hx
    exact (unitaryRegularRank F a (n+1) x (Nat.succ_pos n) hx.1).mpr hx.2
  · intro _ _ x hx s
    obtain ⟨g, _, hg, _⟩ := (unitaryOrbit F a (n+1) x).2 hx.1 s
    exact ⟨g, hg⟩
  · intro x hx
    have hpow : x.val ^ (n+1) = 0 := by
      simpa only [Fintype.card_fin] using NilpotentString.power hx.1
    have he (l : ℕ) : x.val ^ l = 0 ↔ n+1 ≤ l := by
      constructor
      · intro hz
        by_contra! hl
        exact hx.2 (pow_eq_zero_of_le (Nat.le_of_lt_succ hl) hz)
      · intro hl
        exact pow_eq_zero_of_le hl hpow
    obtain ⟨hi, hnear⟩ := hreg x he
    exact ⟨hi, fun z => (hnear.self_of_nhds z).mp⟩

end Langlands.Endoscopy.Tempered
