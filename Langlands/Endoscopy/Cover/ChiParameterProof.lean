import Langlands.Endoscopy.Cover.ChiParameterTransport
import Langlands.Endoscopy.Cover.SignedGaugeProducts
import Langlands.Endoscopy.TransferFactor.ChiChoiceChangeProof
import Langlands.Endoscopy.Cover.RootChiParameterProof

/-! # Proof of `ChiParameterStatement`

The Weil cochains of a cover datum (Kaletha, *On L-embeddings and double covers of tori over
local fields*, Lemma 3.4.4 and Definition 3.4.5) are transported by
`ChiParameterTransport` to the cochains of Langlands–Shelstad §2.5. The differential, the
change of choices and the cocycle property for ζ-data then follow from the classical results
`ChiCochainCoboundary.chiCochainCoboundary`, `ChiChoiceChange.chiCochain_change`,
`ChiChoiceChange.chiCochain_vchange` and `TransferFactor.orbitCochain_isDualCocycle`.
Weil choices are constructed directly. -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Classical

namespace Langlands.Endoscopy.Cover

open LocalDuality TransferFactor ChiParameterTransport

universe u v w

namespace ChiParameterProof

section Group

variable {G : Type*} [CommGroup G]

theorem eq_mul_of_cobdry {a b c g : G} (h : a * b * c⁻¹ = g) (hg : g⁻¹ = g) :
    c = a * b * g := by
  have e : c = a * b * g⁻¹ := by
    rw [← h, mul_inv_rev, inv_inv, mul_comm c, mul_inv_cancel_left]
  rwa [hg] at e

theorem eq_mul_of_cobdry_one {a b c : G} (h : a * b * c⁻¹ = 1) : c = a * b :=
  (mul_inv_eq_one.1 h).symm

end Group

section Coset

variable {W : Type w} [Group W]

/-- The representative of a right coset depends only on the coset. -/
theorem cosetRep_eq_of_mem {H : Subgroup W} (S : Set W) {x y : W} (h : y * x⁻¹ ∈ H) :
    cosetRep H S y = cosetRep H S x := by
  have e : (fun t => t ∈ S ∧ y * t⁻¹ ∈ H) = (fun t => t ∈ S ∧ x * t⁻¹ ∈ H) := by
    funext t
    refine propext (and_congr_right fun _ => ?_)
    have e' : y * t⁻¹ = (y * x⁻¹) * (x * t⁻¹) := by group
    rw [e']
    exact ⟨fun h' => by simpa using H.mul_mem (H.inv_mem h) h', fun h' => H.mul_mem h h'⟩
  show (fun P : W → Prop => if h : ∃ t, P t then h.choose else (1 : W))
      (fun t => t ∈ S ∧ y * t⁻¹ ∈ H) =
    (fun P : W → Prop => if h : ∃ t, P t then h.choose else (1 : W))
      (fun t => t ∈ S ∧ x * t⁻¹ ∈ H)
  rw [e]

variable [TopologicalSpace W] [IsTopologicalGroup W]

theorem isLocallyConstant_cosetRep {H : Subgroup W} (hH : IsOpen (H : Set W)) (S : Set W) :
    IsLocallyConstant (cosetRep H S) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  have hc : Continuous fun y : W => y * x⁻¹ := continuous_id.mul continuous_const
  have hm : (fun y : W => y * x⁻¹) ⁻¹' (H : Set W) ∈ nhds x :=
    hc.continuousAt.preimage_mem_nhds (hH.mem_nhds (by simp [H.one_mem]))
  filter_upwards [hm] with y hy
  exact cosetRep_eq_of_mem S hy

theorem continuous_cosetCocycle {H : Subgroup W} (hH : IsOpen (H : Set W)) (S : Set W)
    (t : W) : Continuous (cosetCocycle H S t) := by
  have h1 : Continuous fun w : W => t * w := continuous_const.mul continuous_id
  show Continuous fun w => t * w * (cosetRep H S (t * w))⁻¹
  exact h1.mul ((isLocallyConstant_cosetRep hH S).continuous.comp h1).inv

end Coset

section Dual

variable {Γ M : Type u} [Group Γ] [AddCommGroup M]
  {ρ : Representation ℤ Γ M} {W : Type w} [TopologicalSpace W]

/-- A map into the analytic dual is continuous when all its coordinates are. -/
theorem continuous_analyticDual {f : W → AnalyticDual ρ}
    (h : ∀ m : M, Continuous fun w => AnalyticDual.character ρ (f w) (Multiplicative.ofAdd m)) :
    Continuous f :=
  continuous_induced_rng.2 (continuous_pi h)

end Dual

section Weil

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {R : Type v} [Finite R]
  {D : CoverDatum F K T R} {W : Type w} [Group W] [TopologicalSpace W]
  {q : W →ₜ* (K ≃ₐ[F] K)}

theorem isOpen_weilFix [DiscreteTopology (K ≃ₐ[F] K)] (a : R) :
    IsOpen (D.weilFix q a : Set W) :=
  (isOpen_discrete {s : K ≃ₐ[F] K | D.act s a = a}).preimage q.continuous

theorem isOpen_weilPairFix [DiscreteTopology (K ≃ₐ[F] K)] (a : R) :
    IsOpen (D.weilPairFix q a : Set W) :=
  (isOpen_discrete {s : K ≃ₐ[F] K | D.act s a = a ∨ D.act s a = D.neg a}).preimage
    q.continuous

variable {art : Subgroup W → W → Kˣ}

/-- The orbit product is multiplicative in the character data. -/
theorem product_mul_data (A : D.WeilChoice q) (χ ζ : R → Kˣ → ℂˣ) (w : W) :
    A.product art (χ * ζ) w = A.product art χ w * A.product art ζ w := by
  unfold CoverDatum.WeilChoice.product
  rw [← map_mul, ← Finset.prod_mul_distrib]
  refine congrArg (AnalyticDual.character _).symm (Finset.prod_congr rfl fun a _ => ?_)
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  simp only [Pi.mul_apply]
  exact ChiCochainCoboundary.tensorPoint_mul_left _ _ _ _

/-- Change of χ-data by ζ-data multiplies the χ-data cochain by the orbit product. -/
theorem chiParameter_mul_data (A : D.WeilChoice q) (p : D.Gauge) (χ ζ : R → Kˣ → ℂˣ)
    (w : W) :
    A.chiParameter art p (χ * ζ) w = A.chiParameter art p χ w * A.product art ζ w := by
  unfold CoverDatum.WeilChoice.chiParameter
  rw [product_mul_data, mul_assoc]

variable [TopologicalSpace K]

/-- The orbit product is continuous. -/
theorem continuous_product [DiscreteTopology (K ≃ₐ[F] K)] [IsTopologicalGroup W]
    (hArt : D.IsArtinFamily q art) (A : D.WeilChoice q) {χ : R → Kˣ → ℂˣ}
    (hχ : D.IsContinuous χ) : Continuous (A.product art χ) := by
  refine continuous_analyticDual fun m => ?_
  unfold CoverDatum.WeilChoice.product
  simp only [MulEquiv.apply_symm_apply, MonoidHom.finsetProd_apply,
    ChiCochainCoboundary.tensorPoint_apply, toAdd_ofAdd]
  refine continuous_finsetProd _ fun a ha => continuous_finsetProd _ fun t _ => ?_
  refine Continuous.zpow ?_ _
  have hmem : ∀ x, cosetCocycle (D.weilFix q a) {A.v₀ a, A.v₁ a} (A.v₀ a)
      (cosetCocycle (D.weilPairFix q a) (A.trans a) t x) ∈ D.weilFix q a := fun x => by
    have hu := ChiCochainCoboundary.cosetCocycle_mem (A.transversal a ha) t x
    have hv : A.v₀ a * cosetCocycle (D.weilPairFix q a) (A.trans a) t x ∈ D.weilPairFix q a :=
      (D.weilPairFix q a).mul_mem (Or.inl (A.v₀_mem a ha)) hu
    exact (ChiCochainCoboundary.cosetRep_spec (A.pair_transversal a ha) hv).2
  have hc := (continuous_cosetCocycle (isOpen_weilFix (D := D) (q := q) a) {A.v₀ a, A.v₁ a}
    (A.v₀ a)).comp (continuous_cosetCocycle (isOpen_weilPairFix (D := D) (q := q) a) (A.trans a : Set W) t)
  exact (hχ a).comp_continuous ((hArt.continuous a).comp_continuous hc hmem)
    fun x => hArt.field a _ (hmem x)

/-- The χ-data cochain is continuous. -/
theorem continuous_chiParameter [DiscreteTopology (K ≃ₐ[F] K)] [IsTopologicalGroup W]
    (hArt : D.IsArtinFamily q art) (A : D.WeilChoice q) (p : D.Gauge) {χ : R → Kˣ → ℂˣ}
    (hχ : D.IsContinuous χ) : Continuous (A.chiParameter art p χ) := by
  show Continuous fun w => D.gaugeChange p A.gauge (q w) * A.product art χ w
  have h1 : Continuous fun w => D.gaugeChange p A.gauge (q w) :=
    (continuous_of_discreteTopology (f := D.gaugeChange p A.gauge)).comp q.continuous
  exact h1.mul (continuous_product hArt A hχ)

theorem gaugeTwoCocycle_inv {Γ : Type*} [Group Γ] {X Y : Type*} [AddCommGroup X]
    [AddCommGroup Y] (ρX : Representation ℤ Γ X) (pair : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ) (S : Finset X)
    (p : X → Prop) (σ τ : Γ) :
    (gaugeTwoCocycle ρX pair S p σ τ)⁻¹ = gaugeTwoCocycle ρX pair S p σ τ := by
  rw [ChiCochainCoboundary.gaugeTwoCocycle_eq_sgnProd, ChiCochainCoboundary.sgnProd_inv]

/-- Kaletha, proof of Lemma 3.4.7, item (3), via LS Lemma 2.5.A, in any gauge: the
differential of the χ-data cochain is the Tits cocycle of the gauge. -/
theorem chiParameter_mul (hArt : D.IsArtinFamily q art) {χ : R → Kˣ → ℂˣ} (hχ : D.IsChi χ)
    (P : D.TitsSystem) (p : D.Gauge) (A : D.WeilChoice q) (v w : W) :
    A.chiParameter art p χ (v * w) =
      A.chiParameter art p χ v * (q v • A.chiParameter art p χ w) *
        lCocycle (P.cocycle p) (q v, q w) := by
  have h := ChiCochainCoboundary.chiCochainCoboundary W (K ≃ₐ[F] K) q.toMonoidHom (Aux D) _
    (auxRep D) (torusAction F K T) (auxPairing D) (auxPairing_invariant D) (auxRoots D)
    (fun w _ hβ => auxRoots_galois D (q w) hβ) (fun _ hβ => auxRoots_neg D hβ)
    (auxChi D q art χ) (isWeilChiDatum hArt hχ) (auxReps D q A) (auxTrans D q A)
    (auxV₀ D q A) (auxV₁ D q A) (isChiChoice A) (gaugePred D p)
    (fun _ hβ => gaugePred_neg D p hβ) v w
  rw [← chiParameter_eq, ← chiParameter_eq, ← chiParameter_eq] at h
  have key : AnalyticDual.character _ (lCocycle (P.cocycle p) (q v, q w)) =
      gaugeTwoCocycle (auxRep D) (auxPairing D) (auxRoots D) (gaugePred D p) (q v) (q w) := by
    change AnalyticDual.character _
      ((AnalyticDual.character _).symm (TwoCocycle.eval _ (P.cocycle p) (q v, q w))) = _
    rw [MulEquiv.apply_symm_apply, P.eval p, titsValue_eq]
  apply (AnalyticDual.character (torusAction F K T)).injective
  rw [map_mul, map_mul, key]
  exact eq_mul_of_cobdry (G := (Multiplicative (cocharacterLattice
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)) →* ℂˣ)) h (gaugeTwoCocycle_inv _ _ _ _ _ _)

/-- Kaletha, Lemma 3.4.4 for ζ-data: the orbit product is a 1-cocycle. -/
theorem product_mul (hArt : D.IsArtinFamily q art) {ζ : R → Kˣ → ℂˣ} (hζ : D.IsZeta ζ)
    (A : D.WeilChoice q) (v w : W) :
    A.product art ζ (v * w) = A.product art ζ v * (q v • A.product art ζ w) := by
  have hC := isChiChoice A
  have h : ChiCochainCoboundary.cobdry q.toMonoidHom (torusAction F K T)
      (fun w => ∏ α ∈ auxReps D q A, orbitCochain q.toMonoidHom (auxRep D) (auxPairing D)
        (auxChi D q art ζ) α (auxTrans D q A α) (auxV₀ D q A α) (auxV₁ D q A α) w) v w = 1 := by
    rw [ChiCochainCoboundary.cobdry_prod]
    refine Finset.prod_eq_one fun α hα => ?_
    rw [ChiCochainCoboundary.cobdry, orbitCochain_isDualCocycle q.toMonoidHom (auxRep D)
      (torusAction F K T) (auxPairing D) (auxPairing_invariant D)
      (isChiQuotientAt hArt hζ (hC.subset hα)) (hC.transversal α hα) (hC.v₀_mem α hα)
      (hC.pm_transversal α hα) v w]
    exact mul_inv_cancel (G := (Multiplicative (cocharacterLattice
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)) →* ℂˣ)) _
  simp only [ChiCochainCoboundary.cobdry, ← product_eq] at h
  apply (AnalyticDual.character (torusAction F K T)).injective
  rw [map_mul]
  exact eq_mul_of_cobdry_one (G := (Multiplicative (cocharacterLattice
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)) →* ℂˣ)) h

/-- The orbit product of ζ-data as an ordinary continuous 1-cocycle. -/
def zetaCocycle [DiscreteTopology (K ≃ₐ[F] K)] [IsTopologicalGroup W]
    (hArt : D.IsArtinFamily q art) {ζ : R → Kˣ → ℂˣ} (hζ : D.IsZeta ζ)
    (hc : D.IsContinuous ζ) (A : D.WeilChoice q) :
    ordinaryCocycles (torusAction F K T) q :=
  ⟨⟨A.product art ζ, continuous_product hArt A hc⟩, fun v w => product_mul hArt hζ A v w⟩

/-- The χ-data cochain in a gauge `p` as a continuous L-homomorphism into the L-group
defined by the Tits cocycle of `p`. -/
def parameterLift [DiscreteTopology (K ≃ₐ[F] K)] [IsTopologicalGroup W]
    (hArt : D.IsArtinFamily q art) {χ : R → Kˣ → ℂˣ} (hχ : D.IsChi χ)
    (hc : D.IsContinuous χ) (P : D.TitsSystem) (p : D.Gauge) (A : D.WeilChoice q) :
    ParameterLift (P.cocycle p) q :=
  ⟨{ MonoidHom.mk' (fun w => (⟨A.chiParameter art p χ w, q w⟩ : TorusLGroup (P.cocycle p)))
      (fun v w => NormalizedTwoCocycle.Extension.ext (chiParameter_mul hArt hχ P p A v w)
        (map_mul q v w)) with
    continuous_toFun :=
      continuous_induced_rng.2 ((continuous_chiParameter hArt A p hc).prodMk q.continuous) },
    fun _ => rfl⟩

theorem parameterLift_left [DiscreteTopology (K ≃ₐ[F] K)] [IsTopologicalGroup W]
    (hArt : D.IsArtinFamily q art) {χ : R → Kˣ → ℂˣ} (hχ : D.IsChi χ)
    (hc : D.IsContinuous χ) (P : D.TitsSystem) (p : D.Gauge) (A : D.WeilChoice q) (w : W) :
    ((parameterLift hArt hχ hc P p A).val w).left = A.chiParameter art p χ w :=
  rfl

/-- The algebra of combining a coboundary with a gauge transition. -/
theorem cobdry_change {M Γ : Type*} [CommGroup M] [Group Γ] [MulDistribMulAction Γ M] (s : Γ)
    (h b g₁ g₂ g₃ c : M) (hg : g₁⁻¹ = g₁) (hb : g₁ * g₂ = b * g₃ * (s • b⁻¹)) :
    h * (g₂ * c) * (s • h)⁻¹ = h * b * (g₃ * c * g₁) * (s • (h * b)⁻¹) := by
  have h2 : g₂ = g₁ * (b * g₃ * (s • b⁻¹)) := by
    calc g₂ = g₁⁻¹ * (g₁ * g₂) := (inv_mul_cancel_left _ _).symm
      _ = _ := by rw [hg, hb]
  rw [h2, mul_inv, smul_mul', smul_inv', smul_inv']
  simp only [mul_assoc, mul_comm, mul_left_comm]

/-- Independence of the choices: two Weil choices, in two gauges, give χ-data cochains that
differ by the gauge change and a coboundary. -/
theorem chiParameter_change (hArt : D.IsArtinFamily q art) {χ : R → Kˣ → ℂˣ} (hχ : D.IsChi χ)
    (p r : D.Gauge) (A B : D.WeilChoice q) :
    ∃ a : AnalyticDual (torusAction F K T), ∀ w,
      B.chiParameter art r χ w = a * (A.chiParameter art p χ w * D.gaugeChange p r (q w)) *
        (q w • a⁻¹) := by
  have hp : ∀ β ∈ auxRoots D, gaugePred D r (-β) ↔ ¬ gaugePred D r β :=
    fun _ hβ => gaugePred_neg D r hβ
  have hne : ∀ α ∈ auxRoots D, -α ≠ α := fun α hα h => by
    have h' := hp α hα
    rw [h] at h'
    exact iff_not_self h'
  obtain ⟨v₀'', v₁'', hc'', h₁⟩ := ChiChoiceChange.chiCochain_change (auxPairing D)
    (torusAction F K T) (auxPairing_invariant D) (isWeilChiDatum hArt hχ)
    (fun w _ hβ => auxRoots_galois D (q w) hβ) (fun _ hβ => auxRoots_neg D hβ)
    (isChiChoice A) (isChiChoice B) hne hp
  obtain ⟨h, hh⟩ := ChiChoiceChange.IsCohom.trans q.toMonoidHom (torusAction F K T) h₁
    (ChiChoiceChange.chiCochain_vchange (torusAction F K T) (auxPairing D)
      (auxPairing_invariant D) (isWeilChiDatum hArt hχ) hc'' (isChiChoice B) _)
  obtain ⟨b, hb⟩ := D.gaugeChange_mul p r A.gauge
  let h' : AnalyticDual (torusAction F K T) := (AnalyticDual.character _).symm h
  refine ⟨h' * b, fun w => ?_⟩
  have hB : B.chiParameter art r χ w = h' * A.chiParameter art r χ w * (q w • h')⁻¹ := by
    have e := hh w
    rw [← chiParameter_eq, ← chiParameter_eq] at e
    exact e
  have hg : (D.gaugeChange p r (q w))⁻¹ = D.gaugeChange p r (q w) := by
    rw [D.gaugeChange_eq, D.signProduct_inv]
  rw [hB]
  exact cobdry_change (q w) h' b _ _ _ (A.product art χ w) hg (hb (q w))

end Weil

section Choice

/-- A subgroup of finite index has a finite right transversal. -/
theorem exists_finset_transversal {W : Type w} [Group W] (H : Subgroup W) [H.FiniteIndex] :
    ∃ S : Finset W, IsRightTransversalIn H Set.univ (S : Set W) := by
  obtain ⟨T, hT, -⟩ := Subgroup.exists_isComplement_right H 1
  refine ⟨(Subgroup.IsComplement.finite_right hT).toFinset, fun _ _ => Set.mem_univ _,
    fun x _ => ?_⟩
  obtain ⟨t, ht, hu⟩ := Subgroup.isComplement_iff_existsUnique_mul_inv_mem.1 hT x
  refine ⟨t.1, ⟨by simp, ht⟩, fun y hy => ?_⟩
  have hyT : y ∈ T := by simpa using hy.1
  exact congrArg Subtype.val (hu ⟨y, hyT⟩ hy.2)

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {R : Type v} [Finite R]
  (D : CoverDatum F K T R) {W : Type w} [Group W] [TopologicalSpace W]
  (q : W →ₜ* (K ≃ₐ[F] K))

theorem act_mul_apply (x y : W) (a : R) :
    D.act (q (x * y)) a = D.act (q x) (D.act (q y) a) := by
  rw [map_mul, map_mul, Equiv.Perm.mul_apply]

/-- The subgroup `W_{±a}` has finite index. -/
theorem finiteIndex_weilPairFix [Finite (K ≃ₐ[F] K)] (a : R) :
    (D.weilPairFix q a).FiniteIndex := by
  have hle : (q : W →* (K ≃ₐ[F] K)).ker ≤ D.weilPairFix q a := fun x hx => by
    left
    rw [show q x = 1 from MonoidHom.mem_ker.1 hx, map_one]
    rfl
  exact Subgroup.finiteIndex_of_le hle

/-- The signed orbit relation in terms of the Weil group. -/
theorem orbit_iff (hq : Function.Surjective q) (a b : R) :
    (∃ w, b = D.act (q w) a ∨ b = D.neg (D.act (q w) a)) ↔ D.signedRel a b := by
  constructor
  · rintro ⟨w, h | h⟩
    · exact ⟨q w, Or.inl h.symm⟩
    · exact ⟨q w, Or.inr (by rw [h, D.invol])⟩
  · rintro ⟨s, h | h⟩
    · obtain ⟨w, rfl⟩ := hq s
      exact ⟨w, Or.inl h.symm⟩
    · obtain ⟨w, rfl⟩ := hq s
      exact ⟨w, Or.inr (by rw [h, D.invol])⟩

/-- One index in every signed orbit. -/
def orbitReps : Finset R := (Set.finite_range fun c : D.Orbit => c.out).toFinset

theorem orbitReps_orbit (hq : Function.Surjective q) (b : R) :
    ∃! a, a ∈ orbitReps D ∧ ∃ w, b = D.act (q w) a ∨ b = D.neg (D.act (q w) a) := by
  refine ⟨(Quotient.mk D.signedRel b).out, ⟨by simp [orbitReps],
    (orbit_iff D q hq _ b).2 (Quotient.mk_out b)⟩, ?_⟩
  rintro a ⟨ha, hrel⟩
  obtain ⟨c, rfl⟩ : ∃ c : D.Orbit, c.out = a := by simpa [orbitReps] using ha
  have e : Quotient.mk D.signedRel c.out = Quotient.mk D.signedRel b :=
    Quotient.sound ((orbit_iff D q hq _ b).1 hrel)
  rw [Quotient.out_eq] at e
  rw [e]

/-- An element of the Weil group interchanging `a` and `-a`, if there is one. -/
def flipElement (a : R) : W :=
  if h : ∃ v, D.act (q v) a = D.neg a then h.choose else 1

theorem act_inv_of_flip {v : W} {a : R} (hv : D.act (q v) a = D.neg a) :
    D.act (q v⁻¹) a = D.neg a := by
  apply D.invol.injective
  rw [D.invol, ← D.commute, ← hv, ← act_mul_apply, inv_mul_cancel, map_one, map_one]
  rfl

theorem pair_transversal_of_flip {v : W} {a : R} (hv : D.act (q v) a = D.neg a) :
    IsRightTransversalIn (D.weilFix q a) (D.weilPairFix q a) {1, v} := by
  have hfix : ∀ x, x ∈ D.weilFix q a ↔ D.act (q x) a = a := fun _ => Iff.rfl
  have hflip : ∀ x, D.act (q (x * v⁻¹)) a = D.neg (D.act (q x) a) := fun x => by
    rw [act_mul_apply, act_inv_of_flip D q hv, D.commute]
  refine ⟨?_, fun x hx => ?_⟩
  · rintro y (rfl | rfl)
    · exact (D.weilPairFix q a).one_mem
    · exact Or.inr hv
  · rcases hx with hx | hx
    · refine ⟨1, ⟨Or.inl rfl, by rw [inv_one, mul_one]; exact hx⟩, ?_⟩
      rintro y ⟨rfl | rfl, hy⟩
      · rfl
      · rw [hfix, hflip, hx] at hy
        exact absurd hy (D.free a)
    · refine ⟨v, ⟨Or.inr rfl, ?_⟩, ?_⟩
      · rw [hfix, hflip, hx, D.invol]
      · rintro y ⟨rfl | rfl, hy⟩
        · rw [inv_one, mul_one, hfix, hx] at hy
          exact absurd hy (D.free a)
        · rfl

theorem pair_transversal_of_not_flip {a : R} (h : ¬ ∃ v, D.act (q v) a = D.neg a) :
    IsRightTransversalIn (D.weilFix q a) (D.weilPairFix q a) {1, 1} := by
  refine ⟨?_, fun x hx => ⟨1, ⟨Or.inl rfl, ?_⟩, ?_⟩⟩
  · rintro y (rfl | rfl) <;> exact (D.weilPairFix q a).one_mem
  · rw [inv_one, mul_one]
    rcases hx with hx | hx
    · exact hx
    · exact absurd ⟨x, hx⟩ h
  · rintro y ⟨rfl | rfl, -⟩ <;> rfl

theorem pair_transversal_flipElement (a : R) :
    IsRightTransversalIn (D.weilFix q a) (D.weilPairFix q a) {1, flipElement D q a} := by
  unfold flipElement
  split_ifs with h
  · exact pair_transversal_of_flip D q h.choose_spec
  · exact pair_transversal_of_not_flip D q h

/-- Weil choices exist (Kaletha, Lemma 3.4.4; LS §2.5). -/
theorem nonempty_weilChoice [Finite (K ≃ₐ[F] K)] (hq : Function.Surjective q) :
    Nonempty (D.WeilChoice q) := by
  have htr : ∀ a, ∃ S : Finset W,
      IsRightTransversalIn (D.weilPairFix q a) Set.univ (S : Set W) := fun a => by
    have := finiteIndex_weilPairFix D q a
    exact exists_finset_transversal _
  choose trans htrans using htr
  have horbit := orbitReps_orbit D q hq
  exact ⟨{
    reps := orbitReps D
    trans := trans
    v₀ := fun _ => 1
    v₁ := flipElement D q
    gauge := ⟨{b | ∃ a ∈ orbitReps D, ∃ t ∈ trans a, b = D.act (q t)⁻¹ a},
      fun b => RootChiParameter.choice_flip D q (orbitReps D) trans horbit
        (fun a _ => htrans a) b⟩
    orbit := horbit
    transversal := fun a _ => htrans a
    v₀_mem := fun a _ => (D.weilFix q a).one_mem
    pair_transversal := fun a _ => pair_transversal_flipElement D q a
    positive := fun _ => Iff.rfl }⟩

end Choice

/-- **Kaletha, Lemma 3.4.4 and §3.4 for χ-data.** Weil choices exist; the orbit product of
ζ-data is a continuous 1-cocycle; the χ-data cochain in any gauge is a continuous
L-homomorphism for every Tits system; it is independent of the choices up to the gauge
change and a coboundary; and changing χ-data by ζ-data multiplies it by the orbit product. -/
theorem chiParameter : ChiParameterStatement.{u, v, w} := by
  intro F K _ _ _ _ _ _ T R _ D W _ _ _ q hq art hArt
  refine ⟨nonempty_weilChoice D q hq,
    fun ζ hζ hc A => ⟨zetaCocycle hArt hζ hc A, fun _ => rfl⟩,
    fun χ hχ hc => ⟨fun P p A => ⟨parameterLift hArt hχ hc P p A,
      parameterLift_left hArt hχ hc P p A⟩,
      fun p r A B => chiParameter_change hArt hχ p r A B,
      fun ζ _ _ p A w => chiParameter_mul_data A p χ ζ w⟩⟩

end ChiParameterProof

end Langlands.Endoscopy.Cover
