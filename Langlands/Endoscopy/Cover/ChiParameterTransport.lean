import Langlands.Endoscopy.Cover.ChiParameter
import Langlands.Endoscopy.TransferFactor.ChiCochainCoboundaryProof
import Langlands.Endoscopy.TransferFactor.ChiDataCochain

/-! # The Weil cochains of a signed set as cochains of Langlands–Shelstad §2.5

A cover datum `D` on a finite signed set `R` is embedded into the lattice
`X ⊕ ℤ^R`, where `X` is the character lattice of `T_K`, by `a ↦ (label a, e_a - e_{-a})`.
The embedding is injective, Galois equivariant and odd, and the pairing with the cocharacters
through the first factor recovers the pairing with the labels. Under it the Weil cochains of
Kaletha, Lemma 3.4.4 and Definition 3.4.5, become the cochains `chiCochain` of LS §2.5. -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Classical

namespace Langlands.Endoscopy.Cover

open LocalDuality TransferFactor

universe u v w

namespace ChiParameterTransport

section Lattice

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {R : Type v} [Finite R]
  (D : CoverDatum F K T R)

/-- The auxiliary character lattice `X ⊕ ℤ^R`. -/
abbrev Aux (_D : CoverDatum F K T R) : Type (max u v) := splitCharacters F K T × (R → ℤ)

/-- The permutation representation of the Galois group on `ℤ^R`. -/
def permRep : Representation ℤ (K ≃ₐ[F] K) (R → ℤ) where
  toFun s := LinearMap.funLeft ℤ ℤ (D.act s⁻¹)
  map_one' := by
    refine LinearMap.ext fun f => funext fun a => ?_
    simp [LinearMap.funLeft_apply]
  map_mul' s r := by
    refine LinearMap.ext fun f => funext fun a => ?_
    simp [LinearMap.funLeft_apply, mul_inv_rev, Module.End.mul_apply]

/-- The Galois representation on the auxiliary lattice. -/
def auxRep : Representation ℤ (K ≃ₐ[F] K) (Aux D) where
  toFun s := (characterLattice.galoisRepresentation F K T s).prodMap (permRep D s)
  map_one' := by
    refine LinearMap.ext fun x => ?_
    simp
  map_mul' s r := by
    refine LinearMap.ext fun x => ?_
    simp [Module.End.mul_apply]

/-- The embedding `a ↦ (label a, e_a - e_{-a})` of the signed set. -/
def emb (a : R) : Aux D := (D.label a, Pi.single a 1 - Pi.single (D.neg a) 1)

theorem emb_neg (a : R) : emb D (D.neg a) = -emb D a := by
  unfold emb
  rw [D.negative, D.invol a, Prod.neg_mk, neg_sub]

theorem auxRep_emb (s : K ≃ₐ[F] K) (a : R) : auxRep D s (emb D a) = emb D (D.act s a) := by
  simp only [auxRep, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.prodMap_apply, emb]
  rw [D.galois]
  refine Prod.ext rfl (funext fun b => ?_)
  have h1 : ∀ c, D.act s⁻¹ b = c ↔ b = D.act s c := fun c => by
    rw [map_inv, Equiv.Perm.inv_eq_iff_eq]
  simp only [permRep, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.funLeft_apply,
    Pi.sub_apply, Pi.single_apply, h1, D.commute]

theorem emb_injective : Function.Injective (emb D) := by
  intro a b h
  by_contra hab
  have hna : a ≠ D.neg a := fun e => D.free a e.symm
  have h2 := congrFun (congrArg Prod.snd h) a
  simp [emb, Pi.single_apply, hna, hab] at h2
  split_ifs at h2
  omega

theorem emb_eq_neg_iff (a b : R) : emb D a = -emb D b ↔ a = D.neg b := by
  rw [← emb_neg, (emb_injective D).eq_iff]

/-- The pairing with the cocharacters through the first factor. -/
def auxPairing : Aux D →ₗ[ℤ]
    cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T) →ₗ[ℤ] ℤ :=
  (latticePairing _).comp (LinearMap.fst ℤ _ _)

theorem auxPairing_invariant (s : K ≃ₐ[F] K) (x : Aux D)
    (y : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)) :
    auxPairing D (auxRep D s x) (torusAction F K T s y) = auxPairing D x y :=
  latticePairing_galoisRepresentation F K T s x.1 y

theorem tensorPoint_emb (z : ℂˣ) (a : R) :
    tensorPoint (auxPairing D) z (emb D a) = tensorPoint (latticePairing _) z (D.label a) :=
  rfl

/-- The image of the signed set. -/
def auxRoots : Finset (Aux D) := (Set.finite_range (emb D)).toFinset

theorem mem_auxRoots {x : Aux D} : x ∈ auxRoots D ↔ ∃ a, emb D a = x := by
  rw [auxRoots, Set.Finite.mem_toFinset, Set.mem_range]

theorem emb_mem (a : R) : emb D a ∈ auxRoots D := (mem_auxRoots D).2 ⟨a, rfl⟩

theorem auxRoots_galois (s : K ≃ₐ[F] K) {x : Aux D} (hx : x ∈ auxRoots D) :
    auxRep D s x ∈ auxRoots D := by
  obtain ⟨a, rfl⟩ := (mem_auxRoots D).1 hx
  rw [auxRep_emb]
  exact emb_mem D _

theorem auxRoots_neg {x : Aux D} (hx : x ∈ auxRoots D) : -x ∈ auxRoots D := by
  obtain ⟨a, rfl⟩ := (mem_auxRoots D).1 hx
  rw [← emb_neg]
  exact emb_mem D _

/-- A gauge as a predicate on the auxiliary lattice. -/
def gaugePred (p : D.Gauge) (x : Aux D) : Prop := ∃ a ∈ p.pos, emb D a = x

theorem gaugePred_emb (p : D.Gauge) (a : R) : gaugePred D p (emb D a) ↔ a ∈ p.pos := by
  constructor
  · rintro ⟨b, hb, e⟩
    rwa [← (emb_injective D) e]
  · exact fun h => ⟨a, h, rfl⟩

theorem gaugePred_neg (p : D.Gauge) {x : Aux D} (hx : x ∈ auxRoots D) :
    gaugePred D p (-x) ↔ ¬ gaugePred D p x := by
  obtain ⟨a, rfl⟩ := (mem_auxRoots D).1 hx
  rw [← emb_neg, gaugePred_emb, gaugePred_emb, p.flip]

/-- Products over the image of the signed set are products over the signed set. -/
theorem prod_filter_auxRoots {M : Type*} [CommMonoid M] (C' : Aux D → Prop) (C : R → Prop)
    {_ : DecidablePred C'} {_ : DecidablePred C} (hC : ∀ a, C' (emb D a) ↔ C a) (g : Aux D → M) :
    ∏ β ∈ auxRoots D with C' β, g β =
      ∏ a ∈ (Set.finite_univ : (Set.univ : Set R).Finite).toFinset with C a, g (emb D a) := by
  symm
  refine Finset.prod_nbij (emb D) ?_ (emb_injective D).injOn ?_ fun a _ => rfl
  · intro a ha
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_univ, true_and] at ha
    exact Finset.mem_filter.2 ⟨emb_mem D a, (hC a).2 ha⟩
  · intro β hβ
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hβ
    obtain ⟨hβR, hβC⟩ := hβ
    obtain ⟨a, rfl⟩ := (mem_auxRoots D).1 hβR
    refine ⟨a, ?_, rfl⟩
    simp only [Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_univ, true_and,
      Set.mem_ofPred_eq]
    exact (hC a).1 hβC

/-- The cochain `s_{p/q}` is the sign cochain `gaugeSign` of LS §2.4. -/
theorem gaugeChange_eq (p r : D.Gauge) (p' r' : Aux D → Prop)
    (hp : ∀ a, p' (emb D a) ↔ a ∈ p.pos) (hr : ∀ a, r' (emb D a) ↔ a ∈ r.pos)
    (s : K ≃ₐ[F] K) :
    AnalyticDual.character _ (D.gaugeChange p r s) =
      gaugeSign (auxRep D) (auxPairing D) (auxRoots D) p' r' s := by
  unfold CoverDatum.gaugeChange gaugeSign
  rw [MulEquiv.apply_symm_apply]
  refine (prod_filter_auxRoots D (M := Multiplicative (cocharacterLattice
    ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)) →* ℂˣ) _ _ (fun a => ?_)
    (tensorPoint (auxPairing D) (-1))).symm
  rw [auxRep_emb, hp, hp, hr, hr]

/-- The Tits cocycle of a gauge is the 2-cocycle `t_p` of LS §2.4. -/
theorem titsValue_eq (p : D.Gauge) (s r : K ≃ₐ[F] K) :
    D.titsValue p (s, r) =
      gaugeTwoCocycle (auxRep D) (auxPairing D) (auxRoots D)
        (gaugePred D p) s r := by
  unfold CoverDatum.titsValue gaugeTwoCocycle
  refine (prod_filter_auxRoots D (M := Multiplicative (cocharacterLattice
    ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)) →* ℂˣ) _ _ (fun a => ?_)
    (tensorPoint (auxPairing D) (-1))).symm
  rw [auxRep_emb, auxRep_emb, gaugePred_emb, gaugePred_emb, gaugePred_emb]

end Lattice

section Weil

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {R : Type v} [Finite R]
  (D : CoverDatum F K T R) {W : Type w} [Group W] [TopologicalSpace W]
  (q : W →ₜ* (K ≃ₐ[F] K))

theorem plusStabilizer_emb (a : R) :
    plusStabilizer q.toMonoidHom (auxRep D) (emb D a) = D.weilFix q a := by
  ext v
  change auxRep D (q v) (emb D a) = emb D a ↔ D.act (q v) a = a
  rw [auxRep_emb, (emb_injective D).eq_iff]

theorem pmStabilizer_emb (a : R) :
    pmStabilizer q.toMonoidHom (auxRep D) (emb D a) = D.weilPairFix q a := by
  ext v
  change auxRep D (q v) (emb D a) = emb D a ∨ auxRep D (q v) (emb D a) = -emb D a ↔
    D.act (q v) a = a ∨ D.act (q v) a = D.neg a
  rw [auxRep_emb, (emb_injective D).eq_iff, emb_eq_neg_iff]

theorem weilFix_neg (a : R) : D.weilFix q (D.neg a) = D.weilFix q a := by
  ext v
  change D.act (q v) (D.neg a) = D.neg a ↔ D.act (q v) a = a
  rw [D.commute]
  exact D.invol.injective.eq_iff

/-- Weil-side characters on the auxiliary lattice: `ι a ↦ χ_a ∘ art_{W_a}`. -/
def auxChi (art : Subgroup W → W → Kˣ) (χ : R → Kˣ → ℂˣ) : Aux D → W → ℂˣ :=
  Function.extend (emb D) (fun a v => χ a (art (D.weilFix q a) v)) fun _ _ => 1

theorem auxChi_emb (art : Subgroup W → W → Kˣ) (χ : R → Kˣ → ℂˣ) (a : R) :
    auxChi D q art χ (emb D a) = fun v => χ a (art (D.weilFix q a) v) :=
  (emb_injective D).extend_apply _ _ a

theorem act_eq_neg_of_flip {a : R} {v : W}
    (hv : auxRep D (q v) (emb D a) = -emb D a) : D.act (q v) a = D.neg a := by
  rwa [auxRep_emb, emb_eq_neg_iff] at hv

section Data

variable [TopologicalSpace K] {D q} {art : Subgroup W → W → Kˣ} (hArt : D.IsArtinFamily q art)
  {χ : R → Kˣ → ℂˣ} (hχ : D.IsCharacterFamily χ)
include hArt hχ

theorem auxChi_map_mul {α : Aux D} (hα : α ∈ auxRoots D) {v v' : W}
    (hv : v ∈ plusStabilizer q.toMonoidHom (auxRep D) α)
    (hv' : v' ∈ plusStabilizer q.toMonoidHom (auxRep D) α) :
    auxChi D q art χ α (v * v') = auxChi D q art χ α v * auxChi D q art χ α v' := by
  obtain ⟨a, rfl⟩ := (mem_auxRoots D).1 hα
  rw [plusStabilizer_emb] at hv hv'
  simp only [auxChi_emb]
  rw [hArt.mul a v hv v' hv', hχ.map_mul a _ (hArt.field a v hv) _ (hArt.field a v' hv')]

theorem auxChi_neg {α : Aux D} (hα : α ∈ auxRoots D) {v : W}
    (hv : v ∈ plusStabilizer q.toMonoidHom (auxRep D) α) :
    auxChi D q art χ (-α) v = (auxChi D q art χ α v)⁻¹ := by
  obtain ⟨a, rfl⟩ := (mem_auxRoots D).1 hα
  rw [plusStabilizer_emb] at hv
  rw [← emb_neg]
  simp only [auxChi_emb]
  rw [weilFix_neg]
  exact hχ.neg a _ (hArt.field a v hv)

theorem auxChi_galois {α : Aux D} (hα : α ∈ auxRoots D) (w : W) {v : W}
    (hv : v ∈ plusStabilizer q.toMonoidHom (auxRep D) α) :
    auxChi D q art χ (auxRep D (q w) α) (w * v * w⁻¹) = auxChi D q art χ α v := by
  obtain ⟨a, rfl⟩ := (mem_auxRoots D).1 hα
  rw [plusStabilizer_emb] at hv
  rw [auxRep_emb]
  simp only [auxChi_emb]
  rw [hArt.conjugate a w v hv]
  exact hχ.galois (q w) a _ (hArt.field a v hv)

end Data

section Datum

variable [TopologicalSpace K] {D q} {art : Subgroup W → W → Kˣ}

/-- χ-data on the signed set give Weil-side χ-data of LS §2.5 on the auxiliary lattice. -/
theorem isWeilChiDatum (hArt : D.IsArtinFamily q art) {χ : R → Kˣ → ℂˣ} (hχ : D.IsChi χ) :
    IsWeilChiDatum q.toMonoidHom (auxRep D) (auxRoots D) (auxChi D q art χ) where
  map_mul _ hα _ hv _ hv' := auxChi_map_mul hArt hχ.toIsCharacterFamily hα hv hv'
  neg _ hα _ hv := auxChi_neg hArt hχ.toIsCharacterFamily hα hv
  galois _ hα w _ hv := auxChi_galois hArt hχ.toIsCharacterFamily hα w hv
  symmetric := by
    intro α hα v hv
    obtain ⟨a, rfl⟩ := (mem_auxRoots D).1 hα
    have h := act_eq_neg_of_flip D q hv
    simp only [auxChi_emb]
    obtain ⟨hpair, hnorm⟩ := hArt.transfer a v h
    rw [hχ.quadratic a ⟨q v, h⟩ _ hpair, ite_eq_right hnorm]

/-- ζ-data on the signed set satisfy, at every auxiliary root `α`, the conditions
`IsChiQuotientAt` of LS (2.5) under which the orbit cochain built from them is a 1-cocycle:
`ζ_α` is a character of `W_{+α}`, conjugation by an element of `W_{±α} \ W_{+α}` inverts it
(by the Galois condition and the condition at `-α`), and it is trivial on `g²` when
`σ_g α = -α` (the trivial transfer of ζ-data). -/
theorem isChiQuotientAt (hArt : D.IsArtinFamily q art) {ζ : R → Kˣ → ℂˣ} (hζ : D.IsZeta ζ)
    {α : Aux D} (hα : α ∈ auxRoots D) :
    IsChiQuotientAt q.toMonoidHom (auxRep D) (auxChi D q art ζ) α where
  map_mul _ hv _ hv' := auxChi_map_mul hArt hζ.toIsCharacterFamily hα hv hv'
  conj g hg hgp v hv := by
    have hflip : auxRep D (q g) α = -α :=
      apply_of_mem_pm_not_mem_plus q.toMonoidHom (auxRep D) hg hgp
    have h := auxChi_galois hArt hζ.toIsCharacterFamily hα g hv
    rw [hflip, auxChi_neg hArt hζ.toIsCharacterFamily hα
      (conj_mem_plus q.toMonoidHom (auxRep D) hg hv)] at h
    rw [← h, inv_inv]
  sq := by
    intro v hv
    obtain ⟨a, rfl⟩ := (mem_auxRoots D).1 hα
    have h := act_eq_neg_of_flip D q hv
    simp only [auxChi_emb]
    exact hζ.trivial a ⟨q v, h⟩ _ (hArt.transfer a v h).1

end Datum

variable {art : Subgroup W → W → Kˣ}

/-- The orbit representatives of a Weil choice, in the auxiliary lattice. -/
def auxReps (A : D.WeilChoice q) : Finset (Aux D) := A.reps.map ⟨emb D, emb_injective D⟩

/-- The coset representatives of a Weil choice, in the auxiliary lattice. -/
def auxTrans (A : D.WeilChoice q) : Aux D → Finset W :=
  Function.extend (emb D) A.trans fun _ => ∅

/-- The first representatives `v₀` of a Weil choice, in the auxiliary lattice. -/
def auxV₀ (A : D.WeilChoice q) : Aux D → W := Function.extend (emb D) A.v₀ fun _ => 1

/-- The second representatives `v₁` of a Weil choice, in the auxiliary lattice. -/
def auxV₁ (A : D.WeilChoice q) : Aux D → W := Function.extend (emb D) A.v₁ fun _ => 1

variable {D q}

theorem auxTrans_emb (A : D.WeilChoice q) (a : R) : auxTrans D q A (emb D a) = A.trans a :=
  (emb_injective D).extend_apply _ _ a

theorem auxV₀_emb (A : D.WeilChoice q) (a : R) : auxV₀ D q A (emb D a) = A.v₀ a :=
  (emb_injective D).extend_apply _ _ a

theorem auxV₁_emb (A : D.WeilChoice q) (a : R) : auxV₁ D q A (emb D a) = A.v₁ a :=
  (emb_injective D).extend_apply _ _ a

theorem mem_auxReps {A : D.WeilChoice q} {x : Aux D} :
    x ∈ auxReps D q A ↔ ∃ a ∈ A.reps, emb D a = x := by
  simp [auxReps]

/-- A Weil choice gives choices `(Λ, S, v₀, v₁)` of LS §2.5 on the auxiliary lattice. -/
theorem isChiChoice (A : D.WeilChoice q) :
    IsChiChoice q.toMonoidHom (auxRep D) (auxRoots D) (auxReps D q A) (auxTrans D q A)
      (auxV₀ D q A) (auxV₁ D q A) where
  subset := by
    intro x hx
    obtain ⟨a, -, rfl⟩ := mem_auxReps.1 hx
    exact emb_mem D a
  orbit := by
    intro β hβ
    obtain ⟨b, rfl⟩ := (mem_auxRoots D).1 hβ
    obtain ⟨a, ⟨ha, w, hw⟩, huniq⟩ := A.orbit b
    refine ⟨emb D a, ⟨mem_auxReps.2 ⟨a, ha, rfl⟩, w, ?_⟩, ?_⟩
    · change emb D b = auxRep D (q w) (emb D a) ∨ emb D b = -auxRep D (q w) (emb D a)
      rw [auxRep_emb, (emb_injective D).eq_iff, emb_eq_neg_iff]
      exact hw
    · rintro x ⟨hx, w', hw'⟩
      obtain ⟨a', ha', rfl⟩ := mem_auxReps.1 hx
      change emb D b = auxRep D (q w') (emb D a') ∨ emb D b = -auxRep D (q w') (emb D a') at hw'
      rw [auxRep_emb, (emb_injective D).eq_iff, emb_eq_neg_iff] at hw'
      rw [huniq a' ⟨ha', w', hw'⟩]
  transversal := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_auxReps.1 hx
    rw [pmStabilizer_emb, auxTrans_emb]
    exact A.transversal a ha
  v₀_mem := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_auxReps.1 hx
    rw [plusStabilizer_emb, auxV₀_emb]
    exact A.v₀_mem a ha
  pm_transversal := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_auxReps.1 hx
    rw [plusStabilizer_emb, pmStabilizer_emb, auxV₀_emb, auxV₁_emb]
    exact A.pair_transversal a ha

/-- The gauge of a Weil choice is the gauge `choiceGauge` of LS §2.5. -/
theorem choiceGauge_emb (A : D.WeilChoice q) (b : R) :
    choiceGauge q.toMonoidHom (auxRep D) (auxReps D q A) (auxTrans D q A) (emb D b) ↔
      b ∈ A.gauge.pos := by
  rw [A.positive b]
  unfold choiceGauge
  constructor
  · rintro ⟨x, hx, t, ht, h⟩
    obtain ⟨a, ha, rfl⟩ := mem_auxReps.1 hx
    rw [auxTrans_emb] at ht
    change emb D b = auxRep D (q t)⁻¹ (emb D a) at h
    rw [auxRep_emb, (emb_injective D).eq_iff] at h
    exact ⟨a, ha, t, ht, h⟩
  · rintro ⟨a, ha, t, ht, h⟩
    refine ⟨emb D a, mem_auxReps.2 ⟨a, ha, rfl⟩, t, by rwa [auxTrans_emb], ?_⟩
    change emb D b = auxRep D (q t)⁻¹ (emb D a)
    rw [auxRep_emb, h]

/-- The orbit product of a Weil choice is the product of the orbit cochains of LS (2.5). -/
theorem product_eq (A : D.WeilChoice q) (χ : R → Kˣ → ℂˣ) (w : W) :
    AnalyticDual.character _ (A.product art χ w) =
      ∏ α ∈ auxReps D q A, orbitCochain q.toMonoidHom (auxRep D) (auxPairing D)
        (auxChi D q art χ) α (auxTrans D q A α) (auxV₀ D q A α) (auxV₁ D q A α) w := by
  unfold CoverDatum.WeilChoice.product
  rw [MulEquiv.apply_symm_apply, auxReps, Finset.prod_map]
  refine Finset.prod_congr rfl fun a _ => ?_
  simp only [Function.Embedding.coeFn_mk, auxTrans_emb, auxV₀_emb, auxV₁_emb]
  unfold orbitCochain chiSection
  rw [pmStabilizer_emb, plusStabilizer_emb, auxChi_emb]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [auxRep_emb]
  rfl

/-- The χ-data cochain of a Weil choice in a gauge `p` is the cochain `r_p` of LS §2.5. -/
theorem chiParameter_eq (A : D.WeilChoice q) (p : D.Gauge) (χ : R → Kˣ → ℂˣ) (w : W) :
    AnalyticDual.character _ (A.chiParameter art p χ w) =
      chiCochain q.toMonoidHom (auxRep D) (auxPairing D) (auxRoots D) (auxChi D q art χ)
        (gaugePred D p) (auxReps D q A) (auxTrans D q A) (auxV₀ D q A) (auxV₁ D q A) w := by
  unfold CoverDatum.WeilChoice.chiParameter chiCochain
  rw [map_mul, product_eq,
    gaugeChange_eq D p A.gauge _ _ (gaugePred_emb D p) (choiceGauge_emb A)]
  rfl

end Weil

end ChiParameterTransport

end Langlands.Endoscopy.Cover
