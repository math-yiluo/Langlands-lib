import Langlands.GaloisCohomology.Local.Invariant
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.FieldTheory.Galois.Profinite

/-! # The profinite multiplicative group `u` and its canonical extension `W`

Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016), §3.1–§3.2
and §4.5. The finite levels `u_{E/F,n}` are indexed by the open normal subgroups `N` of
`Γ = Gal(K/F)`, with `Γ_{E/F} = Γ ⧸ N` for the fixed field `E` of `N`.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local

universe u

variable (F K : Type u) [Field F] [Field K] [Algebra F K]

/-- An index `(E/F, n)` of Kaletha's category `𝓘₀`: the open normal subgroup `N = Gal(K/E)`
of `Γ` and a positive integer `n`. -/
@[ext]
structure Level where
  subgroup : OpenNormalSubgroup (K ≃ₐ[F] K)
  order : ℕ+

namespace Level

variable {F K}

/-- `(E/F, n) ≤ (E'/F, m)` when `E ⊆ E'` and `n ∣ m`, that is `Gal(K/E') ≤ Gal(K/E)`. -/
instance : LE (Level F K) where
  le i j := (j.subgroup : Subgroup (K ≃ₐ[F] K)) ≤ i.subgroup ∧ (i.order : ℕ) ∣ j.order

/-- The finite group `Γ_{E/F} = Γ ⧸ N`. -/
abbrev Quot (i : Level F K) := (K ≃ₐ[F] K) ⧸ (i.subgroup : Subgroup (K ≃ₐ[F] K))

end Level

variable {F K}

/-- Functions `Γ ⧸ N → Kˣ`; the type synonym carries Kaletha's twisted Galois action
`(σ f)(τ) = σ(f(σ⁻¹ τ))` rather than the pointwise one. -/
def LevelMaps (i : Level F K) := i.Quot → Kˣ

instance (i : Level F K) : CommGroup (LevelMaps i) :=
  inferInstanceAs (CommGroup (i.Quot → Kˣ))

/-- The Galois action `(σ f)(τ) = σ(f(σ⁻¹ τ))` of Kaletha §3.1 on `Maps(Γ_{E/F}, Kˣ)`. -/
instance (i : Level F K) : MulDistribMulAction (K ≃ₐ[F] K) (LevelMaps i) where
  smul σ f := fun x => Units.map (σ : K →* K) (f (σ⁻¹ • x))
  one_smul f := by
    funext x
    change Units.map ((1 : K ≃ₐ[F] K) : K →* K) (f ((1 : K ≃ₐ[F] K)⁻¹ • x)) = f x
    ext
    simp
  mul_smul σ τ f := by
    funext x
    change Units.map ((σ * τ : K ≃ₐ[F] K) : K →* K) (f ((σ * τ)⁻¹ • x)) =
      Units.map (σ : K →* K) (Units.map (τ : K →* K) (f (τ⁻¹ • σ⁻¹ • x)))
    rw [mul_inv_rev, mul_smul]
    ext
    rfl
  smul_mul σ f g := by
    funext x
    change Units.map (σ : K →* K) ((f * g) (σ⁻¹ • x)) =
      Units.map (σ : K →* K) (f (σ⁻¹ • x)) * Units.map (σ : K →* K) (g (σ⁻¹ • x))
    exact map_mul _ _ _
  smul_one σ := by
    funext x
    change Units.map (σ : K →* K) 1 = 1
    exact map_one _

theorem LevelMaps.smul_apply {i : Level F K} (σ : K ≃ₐ[F] K) (f : LevelMaps i) (x : i.Quot) :
    (σ • f) x = Units.map (σ : K →* K) (f (σ⁻¹ • x)) := rfl

/-- `R_{E/F}[n](K) = Maps(Γ_{E/F}, μ_n(K))`. -/
def levelR (i : Level F K) : Subgroup (LevelMaps i) where
  carrier := {f | ∀ x, f x ^ (i.order : ℕ) = 1}
  one_mem' x := one_pow _
  mul_mem' {f g} hf hg x := by
    change (f x * g x) ^ (i.order : ℕ) = 1
    rw [mul_pow, hf x, hg x, one_mul]
  inv_mem' {f} hf x := by
    change (f x)⁻¹ ^ (i.order : ℕ) = 1
    rw [inv_pow, hf x, inv_one]

/-- The diagonal copy of `μ_n(K)`: constant maps with value an `n`-th root of unity. -/
def levelDiagonal (i : Level F K) : Subgroup (LevelMaps i) where
  carrier := {f | ∃ c : Kˣ, c ^ (i.order : ℕ) = 1 ∧ ∀ x, f x = c}
  one_mem' := ⟨1, one_pow _, fun _ => rfl⟩
  mul_mem' {f g} := by
    rintro ⟨c, hc, hf⟩ ⟨d, hd, hg⟩
    exact ⟨c * d, by rw [mul_pow, hc, hd, one_mul], fun x => by
      change f x * g x = c * d
      rw [hf, hg]⟩
  inv_mem' {f} := by
    rintro ⟨c, hc, hf⟩
    exact ⟨c⁻¹, by rw [inv_pow, hc, inv_one], fun x => by
      change (f x)⁻¹ = c⁻¹
      rw [hf]⟩

theorem levelDiagonal_le (i : Level F K) : levelDiagonal i ≤ levelR i := by
  rintro f ⟨c, hc, hf⟩ x
  rw [hf, hc]

theorem smul_mem_levelR {i : Level F K} (σ : K ≃ₐ[F] K) {f : LevelMaps i}
    (hf : f ∈ levelR i) : σ • f ∈ levelR i := fun x => by
  rw [LevelMaps.smul_apply, ← map_pow, hf, map_one]

theorem smul_mem_levelDiagonal {i : Level F K} (σ : K ≃ₐ[F] K) {f : LevelMaps i}
    (hf : f ∈ levelDiagonal i) : σ • f ∈ levelDiagonal i := by
  obtain ⟨c, hc, hf⟩ := hf
  exact ⟨Units.map (σ : K →* K) c, by rw [← map_pow, hc, map_one], fun x => by
    rw [LevelMaps.smul_apply, hf]⟩

/-- The Galois action on `R_{E/F}[n](K)`. -/
def levelRAction (i : Level F K) (σ : K ≃ₐ[F] K) : levelR i →* levelR i where
  toFun f := ⟨σ • f.val, smul_mem_levelR σ f.property⟩
  map_one' := Subtype.ext (smul_one σ)
  map_mul' f g := Subtype.ext (smul_mul' σ f.val g.val)

/-- Kaletha's `u_{E/F,n}(K)`, the cokernel of the diagonal `μ_n → R_{E/F}[n]` on
`K`-points (exact on `K`-points because `K` is separably closed and `μ_n` is smooth in the
characteristic-zero setting of the source). -/
abbrev LevelU (i : Level F K) := levelR i ⧸ (levelDiagonal i).subgroupOf (levelR i)

/-- The Galois action on `u_{E/F,n}(K)`. -/
def levelUAction (i : Level F K) (σ : K ≃ₐ[F] K) : LevelU i →* LevelU i :=
  QuotientGroup.map _ _ (levelRAction i σ) (by
    intro f hf
    exact smul_mem_levelDiagonal σ hf)

theorem levelUAction_mk (i : Level F K) (σ : K ≃ₐ[F] K) (f : levelR i) :
    levelUAction i σ (QuotientGroup.mk f) = QuotientGroup.mk (levelRAction i σ f) := rfl

instance (i : Level F K) : MulDistribMulAction (K ≃ₐ[F] K) (LevelU i) where
  smul σ x := levelUAction i σ x
  one_smul x := by
    induction x using QuotientGroup.induction_on with
    | H f => exact congrArg QuotientGroup.mk (Subtype.ext (one_smul _ f.val))
  mul_smul σ τ x := by
    induction x using QuotientGroup.induction_on with
    | H f => exact congrArg QuotientGroup.mk (Subtype.ext (mul_smul σ τ f.val))
  smul_mul σ x y := map_mul (levelUAction i σ) x y
  smul_one σ := map_one (levelUAction i σ)

/-- Each finite level carries the discrete topology. -/
instance (i : Level F K) : TopologicalSpace (LevelU i) := ⊥

instance (i : Level F K) : DiscreteTopology (LevelU i) := ⟨rfl⟩

section Transition

variable [IsGalois F K]

/-- `Γ ⧸ N` is finite for `N` open in the compact group `Γ`. -/
instance (i : Level F K) : Finite i.Quot :=
  Subgroup.quotient_finite_of_isOpen _ i.subgroup.toOpenSubgroup.isOpen

noncomputable instance (i : Level F K) : Fintype i.Quot := Fintype.ofFinite _

variable {i j : Level F K}

/-- The map `Γ_{E'/F} → Γ_{E/F}` for `E ⊆ E'`. -/
def quotMap (h : i ≤ j) : j.Quot →* i.Quot :=
  QuotientGroup.map _ _ (MonoidHom.id _) h.1

omit [IsGalois F K] in
theorem quotMap_smul (h : i ≤ j) (σ : K ≃ₐ[F] K) (b : j.Quot) :
    quotMap h (σ • b) = σ • quotMap h b := by
  induction b using QuotientGroup.induction_on with
  | H τ => rfl

open Classical in
/-- The fibre of `Γ_{E'/F} → Γ_{E/F}` over `a`. -/
def fibre (h : i ≤ j) (a : i.Quot) : Finset j.Quot :=
  Finset.univ.filter fun b => quotMap h b = a

open Classical in
theorem mem_fibre (h : i ≤ j) (a : i.Quot) (b : j.Quot) :
    b ∈ fibre h a ↔ quotMap h b = a := by
  simp [fibre]

/-- Kaletha's transition map (3.2): `(p f)(a) = ∏_{b ↦ a} f(b)^{m/n}`. -/
def transitionMaps (h : i ≤ j) : LevelMaps j →* LevelMaps i where
  toFun f a := ∏ b ∈ fibre h a, f b ^ ((j.order : ℕ) / (i.order : ℕ))
  map_one' := by
    funext a
    change ∏ b ∈ fibre h a, (1 : Kˣ) ^ ((j.order : ℕ) / (i.order : ℕ)) = 1
    simp
  map_mul' f g := by
    funext a
    change ∏ b ∈ fibre h a, (f b * g b) ^ ((j.order : ℕ) / (i.order : ℕ)) =
      (∏ b ∈ fibre h a, f b ^ ((j.order : ℕ) / (i.order : ℕ))) *
        ∏ b ∈ fibre h a, g b ^ ((j.order : ℕ) / (i.order : ℕ))
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun b _ => mul_pow _ _ _

theorem transitionMaps_apply (h : i ≤ j) (f : LevelMaps j) (a : i.Quot) :
    transitionMaps h f a = ∏ b ∈ fibre h a, f b ^ ((j.order : ℕ) / (i.order : ℕ)) := rfl

theorem transitionMaps_mem_levelR (h : i ≤ j) {f : LevelMaps j} (hf : f ∈ levelR j) :
    transitionMaps h f ∈ levelR i := fun a => by
  rw [transitionMaps_apply, ← Finset.prod_pow]
  refine Finset.prod_eq_one fun b _ => ?_
  rw [← pow_mul, Nat.div_mul_cancel h.2, hf b]

theorem card_fibre (h : i ≤ j) (a a' : i.Quot) : (fibre h a).card = (fibre h a').card := by
  obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨γ', rfl⟩ := QuotientGroup.mk_surjective a'
  refine Finset.card_bij' (fun b _ => (γ' * γ⁻¹) • b) (fun b _ => (γ * γ'⁻¹) • b) ?_ ?_ ?_ ?_
  · intro b hb
    rw [mem_fibre] at hb ⊢
    rw [quotMap_smul, hb]
    change ((γ' * γ⁻¹ * γ : K ≃ₐ[F] K) : i.Quot) = γ'
    rw [inv_mul_cancel_right]
  · intro b hb
    rw [mem_fibre] at hb ⊢
    rw [quotMap_smul, hb]
    change ((γ * γ'⁻¹ * γ' : K ≃ₐ[F] K) : i.Quot) = γ
    rw [inv_mul_cancel_right]
  · intro b _
    rw [smul_smul, mul_assoc, inv_mul_cancel_left, mul_inv_cancel, one_smul]
  · intro b _
    rw [smul_smul, mul_assoc, inv_mul_cancel_left, mul_inv_cancel, one_smul]

theorem transitionMaps_mem_levelDiagonal (h : i ≤ j) {f : LevelMaps j}
    (hf : f ∈ levelDiagonal j) : transitionMaps h f ∈ levelDiagonal i := by
  obtain ⟨c, hc, hf⟩ := hf
  refine ⟨c ^ ((j.order : ℕ) / (i.order : ℕ) * (fibre h 1).card), ?_, fun a => ?_⟩
  · rw [← pow_mul, mul_right_comm, Nat.div_mul_cancel h.2, pow_mul, hc, one_pow]
  · rw [transitionMaps_apply, Finset.prod_congr rfl fun b _ => by rw [hf b], Finset.prod_const,
      ← pow_mul, card_fibre h a 1]

theorem transitionMaps_smul (h : i ≤ j) (σ : K ≃ₐ[F] K) (f : LevelMaps j) :
    transitionMaps h (σ • f) = σ • transitionMaps h f := by
  funext a
  rw [transitionMaps_apply, LevelMaps.smul_apply, transitionMaps_apply, map_prod]
  refine Finset.prod_nbij' (fun b => σ⁻¹ • b) (fun b => σ • b) ?_ ?_ ?_ ?_ ?_
  · intro b hb
    rw [mem_fibre] at hb ⊢
    rw [quotMap_smul, hb]
  · intro b hb
    rw [mem_fibre] at hb ⊢
    rw [quotMap_smul, hb, smul_inv_smul]
  · intro b _
    exact smul_inv_smul σ b
  · intro b _
    exact inv_smul_smul σ b
  · intro b _
    rw [LevelMaps.smul_apply, map_pow]

/-- The transition map on `R_{E/F}[n](K)`. -/
def transitionR (h : i ≤ j) : levelR j →* levelR i :=
  ((transitionMaps h).comp (levelR j).subtype).codRestrict _ fun f =>
    transitionMaps_mem_levelR h f.property

/-- The transition map `u_{E'/F,m}(K) → u_{E/F,n}(K)` induced by (3.2). -/
def transitionU (h : i ≤ j) : LevelU j →* LevelU i :=
  QuotientGroup.map _ _ (transitionR h) fun _ hf =>
    transitionMaps_mem_levelDiagonal h hf

theorem transitionU_smul (h : i ≤ j) (σ : K ≃ₐ[F] K) (x : LevelU j) :
    transitionU h (σ • x) = σ • transitionU h x := by
  induction x using QuotientGroup.induction_on with
  | H f => exact congrArg QuotientGroup.mk (Subtype.ext (transitionMaps_smul h σ f.val))

end Transition

section U

variable [IsGalois F K]
variable (F K)

/-- Kaletha's `u = lim u_{E/F,n}` on `K`-points: the compatible families in the product of the
finite levels, with the product (profinite) topology. -/
def uSubgroup : Subgroup (∀ i : Level F K, LevelU i) where
  carrier := {x | ∀ (i j : Level F K) (h : i ≤ j), transitionU h (x j) = x i}
  one_mem' i j h := map_one _
  mul_mem' {x y} hx hy i j h := by
    change transitionU h (x j * y j) = x i * y i
    rw [map_mul, hx i j h, hy i j h]
  inv_mem' {x} hx i j h := by
    change transitionU h (x j)⁻¹ = (x i)⁻¹
    rw [map_inv, hx i j h]

/-- The group `u(K)` of `K`-points of Kaletha's profinite multiplicative group `u`. -/
abbrev U := ↥(uSubgroup F K)

variable {F K}

instance : MulDistribMulAction (K ≃ₐ[F] K) (U F K) where
  smul σ x := ⟨fun i => σ • x.val i, fun i j h => by
    change transitionU h (σ • x.val j) = σ • x.val i
    rw [transitionU_smul, x.property i j h]⟩
  one_smul x := Subtype.ext (funext fun i => one_smul _ (x.val i))
  mul_smul σ τ x := Subtype.ext (funext fun i => mul_smul σ τ (x.val i))
  smul_mul σ x y := Subtype.ext (funext fun i => smul_mul' σ (x.val i) (y.val i))
  smul_one σ := Subtype.ext (funext fun i => smul_one σ)

theorem U.smul_val (σ : K ≃ₐ[F] K) (x : U F K) (i : Level F K) :
    (σ • x).val i = σ • x.val i := rfl

/-- The projection `u → u_{E/F,n}`. -/
def levelProj (i : Level F K) : U F K →* LevelU i :=
  (Pi.evalMonoidHom (fun i : Level F K => LevelU i) i).comp (uSubgroup F K).subtype

/-- An algebraic homomorphism from `u` to a finite group: one that factors through a finite
level `u_{E/F,n}` (Kaletha §3.1). Over a separably closed field of characteristic zero every
homomorphism of the constant finite groups of `K`-points is algebraic. -/
def IsAlgebraicHom {A : Type*} [Group A] (φ : U F K →* A) : Prop :=
  ∃ (i : Level F K) (ψ : LevelU i →* A), φ = ψ.comp (levelProj i)

end U

section Character

variable [IsGalois F K]

/-- The value of the Galois-invariant character `a · ∑_{τ ∈ Γ_{E/F}} [τ]` of `R_{E/F}[n]` at
`f`, namely `∏_τ f(τ)^a`; here `[τ](f) = f(τ)`. -/
def levelCharacterR (i : Level F K) (a : ℕ) : levelR i →* Kˣ where
  toFun f := ∏ x : i.Quot, f.val x ^ a
  map_one' := Finset.prod_eq_one fun x _ => by
    change (1 : Kˣ) ^ a = 1
    exact one_pow a
  map_mul' f g := by
    change ∏ x : i.Quot, (f.val x * g.val x) ^ a = _
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun x _ => mul_pow _ _ _

/-- The character `a · N_{E/F}` of `u_{E/F,n}`, defined when `n ∣ a [E : F]`; the invariant
characters of `u_{E/F,n}` are exactly these (Kaletha, proof of Theorem 3.1). -/
def levelCharacter (i : Level F K) (a : ℕ)
    (ha : (i.order : ℕ) ∣ a * (i.subgroup : Subgroup (K ≃ₐ[F] K)).index) :
    LevelU i →* Kˣ :=
  QuotientGroup.lift _ (levelCharacterR i a) (by
    rintro f ⟨c, hc, hf⟩
    change ∏ x : i.Quot, f.val x ^ a = 1
    have hf' : ∀ x, f.val x = c := hf
    simp only [hf', Finset.prod_const, Finset.card_univ]
    rw [← pow_mul, ← Nat.card_eq_fintype_card]
    change c ^ (a * (i.subgroup : Subgroup (K ≃ₐ[F] K)).index) = 1
    obtain ⟨k, hk⟩ := ha
    rw [hk, pow_mul, hc, one_pow])

end Character

section Extension

variable [IsGalois F K]
variable (F K)

/-- An extension `1 → u → W → Γ → 1` of profinite groups (Kaletha §3.2): `W` is a compact,
Hausdorff, totally disconnected topological group, `u(K)` embeds continuously as the kernel of
a continuous surjection onto `Γ`, and conjugation in `W` induces the Galois action on `u`. -/
structure UExtension where
  carrier : Type u
  [group : Group carrier]
  [topologicalSpace : TopologicalSpace carrier]
  [isTopologicalGroup : IsTopologicalGroup carrier]
  [compactSpace : CompactSpace carrier]
  [t2Space : T2Space carrier]
  [totallyDisconnectedSpace : TotallyDisconnectedSpace carrier]
  incl : U F K →* carrier
  continuous_incl : Continuous incl
  injective_incl : Function.Injective incl
  proj : carrier →* (K ≃ₐ[F] K)
  continuous_proj : Continuous proj
  surjective_proj : Function.Surjective proj
  range_incl : incl.range = proj.ker
  conj_incl : ∀ (w : carrier) (x : U F K), w * incl x * w⁻¹ = incl (proj w • x)

attribute [instance] UExtension.group UExtension.topologicalSpace UExtension.isTopologicalGroup
  UExtension.compactSpace UExtension.t2Space UExtension.totallyDisconnectedSpace

variable {F K}

/-- The inhomogeneous cochain underlying a cocycle of the locally constant cochain model. -/
def cocycleFunction {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {k : Type u} [CommRing k] (A : Rep.{u} k G) [IsSmoothRep A] {n : ℕ}
    (c : cocycles A n) : (Fin n → G) → A :=
  (show locallyConstantCochains A n from ((cochains A).iCycles n).hom c).1

/-- A locally constant function `Γ × Γ → Kˣ`, read as an inhomogeneous `2`-cochain with values
in the units module, represents a class `x ∈ H²(Γ, Kˣ)` whose invariant is `q`. -/
def HasInvariant (inv : cohomology (unitsModule F K) 2 → RationalModIntegers)
    (f : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → Kˣ) (q : RationalModIntegers) : Prop :=
  ∃ c : cocycles (unitsModule F K) 2,
    cocycleFunction (unitsModule F K) c = (fun v => Additive.ofMul (f (v 0) (v 1))) ∧
    inv (cohomologyπ (unitsModule F K) 2 c) = q

/-- The extension `W` has Kaletha's canonical class `ξ ∈ H²(Γ, u)`, the class corresponding to
`-1` (Kaletha §3.1, after Theorem 3.1). For a continuous section `s` of `W → Γ` the `2`-cocycle
`ξ_s(σ, τ) = s(σ) s(τ) s(στ)⁻¹` takes values in `u`; under the Poitou–Tate pairing of
`H²(Γ, u_{E/F,n})` with the invariant characters `a · N_{E/F}` of `u_{E/F,n}` (`n ∣ a[E:F]`)
the class `-1` is the one with `inv_F(a N_{E/F}(ξ_s)) = -a/n` (Kaletha, proof of Theorem 3.1 and
of Lemma 4.5(2)). -/
def UExtension.IsCanonical (inv : cohomology (unitsModule F K) 2 → RationalModIntegers)
    (W : UExtension F K) : Prop :=
  ∃ (s : (K ≃ₐ[F] K) → W.carrier) (ξ : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → U F K),
    Continuous s ∧ (∀ σ, W.proj (s σ) = σ) ∧
    (∀ σ τ, W.incl (ξ σ τ) = s σ * s τ * (s (σ * τ))⁻¹) ∧
    ∀ (i : Level F K) (a : ℕ)
      (ha : (i.order : ℕ) ∣ a * (i.subgroup : Subgroup (K ≃ₐ[F] K)).index),
      HasInvariant inv (fun σ τ => levelCharacter i a ha (levelProj i (ξ σ τ)))
        (-rationalClass ((a : ℚ) / (i.order : ℕ)))

end Extension

section LocalInvariant

variable (F K)

/-- `inv` is the local invariant `H²(Γ, Kˣ) → ℚ/ℤ` of a local field `F` of characteristic zero
with separable closure `K`: the Library's invariant `GaloisCohomology.Local.invariant` for a
nonarchimedean local field (normalized by the arithmetic Frobenius), and for `F ≅ ℝ` or `ℂ`
the map sending a nonzero class to `1/2` (the convention of
`GaloisCohomology.realInvariant`; the group has at most two elements). -/
inductive IsLocalInvariant [IsSepClosure F K] :
    (cohomology (unitsModule F K) 2 → RationalModIntegers) → Prop
  | nonarchimedean (v : ValuativeRel F) (t : TopologicalSpace F)
      (hF : @IsNonarchimedeanLocalField F _ v t) (h0 : CharZero F) :
      IsLocalInvariant (@GaloisCohomology.Local.invariant F _ v t hF K _ _ _)
  | archimedean (hF : Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ)) :
      IsLocalInvariant (fun y => by classical exact if y = 0 then 0 else rationalClass (1 / 2))

end LocalInvariant

end Langlands.Endoscopy.Rigid
