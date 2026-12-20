import Langlands.GroupScheme.Lie.SubgroupEqualityProof
import Langlands.GroupScheme.Torus.FixedSubgroupSmoothAlgebraBridge
import Langlands.CommutativeAlgebra.HenselianSections
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.FinitePresentation
import Mathlib.Data.ZMod.Basic

/-! # Henselian lifting of twisted fixed points of a finite-order endomorphism -/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.GroupScheme.TwistedFixed

set_option backward.isDefEq.respectTransparency false

section Averaging

/-- Averaging over a finite group of invertible order turns a lift of an invariant algebra
map along a square-zero ideal into an invariant lift. -/
theorem exists_invariant_lift {R A B : Type u} [CommRing R] [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] [Algebra.FormallySmooth R A] {Θ : Type*} [Group Θ] [Fintype Θ]
    (hn : IsUnit (Fintype.card Θ : R)) (σ : Θ → A →ₐ[R] A)
    (hσ : ∀ s t x, σ t (σ s x) = σ (s * t) x) (I : Ideal B) (hI : I ^ 2 = ⊥)
    (f : A →ₐ[R] B ⧸ I) (hf : ∀ t x, f (σ t x) = f x) :
    ∃ k : A →ₐ[R] B, (Ideal.Quotient.mkₐ R I).comp k = f ∧
      ∀ t x, k (σ t x) = k x := by
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.comp_surjective R A I hI f
  have hg' (x : A) : (Ideal.Quotient.mkₐ R I) (g x) = f x := DFunLike.congr_fun hg x
  let n : Bˣ := Units.map (algebraMap R B).toMonoidHom hn.unit
  have hnB : (n : B) = (Fintype.card Θ : B) := by
    change algebraMap R B (hn.unit : R) = _
    rw [hn.unit_spec, map_natCast]
  let invN : B := ↑n⁻¹
  have hinvN : invN * (Fintype.card Θ : B) = 1 := by
    rw [← hnB]
    exact n.inv_mul
  have hscale (v : B) : invN * (Fintype.card Θ • v) = v := by
    rw [nsmul_eq_mul, ← mul_assoc, hinvN, one_mul]
  let δ (t : Θ) (x : A) := g (σ t x) - g x
  have hδ (t : Θ) (x : A) : δ t x ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk R]
    change (Ideal.Quotient.mkₐ R I) (g (σ t x) - g x) = 0
    rw [map_sub, hg', hg', hf, sub_self]
  have hmul {x y : B} (hx : x ∈ I) (hy : y ∈ I) : x * y = 0 := by
    have h : x * y ∈ I ^ 2 := by rw [pow_two]; exact Ideal.mul_mem_mul hx hy
    rw [hI] at h
    exact h
  have hδmul (t : Θ) (x y : A) : δ t (x * y) = g x * δ t y + δ t x * g y := by
    have h := hmul (hδ t x) (hδ t y)
    dsimp [δ] at h ⊢
    rw [map_mul, map_mul, map_mul]
    linear_combination h
  let d (x : A) := invN * ∑ t : Θ, δ t x
  have hd (x : A) : d x ∈ I :=
    I.mul_mem_left _ (I.sum_mem fun t _ => hδ t x)
  let k : A →ₐ[R] B :=
    { toFun := fun x => g x + d x
      map_one' := by simp [d, δ]
      map_zero' := by simp [d, δ]
      map_add' := by
        intro x y
        have hδadd (t : Θ) : δ t (x + y) = δ t x + δ t y := by
          simp only [δ, map_add]
          ring
        simp only [d, hδadd, Finset.sum_add_distrib, mul_add, map_add]
        ring
      map_mul' := by
        intro x y
        have h : d x * d y = 0 := hmul (hd x) (hd y)
        simp only [map_mul, add_mul, mul_add, h, add_zero]
        have hdmul : d (x * y) = g x * d y + d x * g y := by
          simp only [d, hδmul, Finset.sum_add_distrib, ← Finset.mul_sum,
            ← Finset.sum_mul, mul_assoc, mul_add]
          ring
        rw [hdmul]
        ring
      commutes' := by
        intro r
        simp [d, δ] }
  have hk (x : A) : k x = invN * ∑ t : Θ, g (σ t x) := by
    change g x + invN * ∑ t : Θ, (g (σ t x) - g x) = _
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, mul_sub, hscale]
    ring
  refine ⟨k, ?_, ?_⟩
  · apply AlgHom.ext
    intro x
    change (Ideal.Quotient.mkₐ R I) (g x + d x) = f x
    rw [map_add, ← AlgHom.comp_apply, hg, Ideal.Quotient.mkₐ_eq_mk R,
      Ideal.Quotient.eq_zero_iff_mem.mpr (hd x), add_zero]
  · intro s x
    simp only [hk, hσ]
    congr 1
    exact Equiv.sum_comp (Equiv.mulLeft s) (fun t => g (σ t x))

end Averaging

section Points

variable {R₀ : CommRingCat.{u}} (H : GroupScheme (Spec R₀)) (β : H ⟶ H)

/-- The twisted norm `c · β(c) ⋯ β^{n-1}(c)`, defined by `N₀ = 1` and
`N_{n+1} = c · β(N_n)`. -/
def twistNorm {B : Type u} [CommRing B] [Algebra R₀ B] (c : Lie.AffinePoints H B) :
    ℕ → Lie.AffinePoints H B
  | 0 => 1
  | n + 1 => c * (twistNorm c n ≫ β.hom.hom)

/-- The twisted endomorphism `p ↦ β(p) c⁻¹` of the points with values in `B`. -/
def twist {B : Type u} [CommRing B] [Algebra R₀ B] (c : Lie.AffinePoints H B)
    (p : Lie.AffinePoints H B) : Lie.AffinePoints H B :=
  (p ≫ β.hom.hom) * c⁻¹

variable {H}

theorem inv_comp_hom {B : Type u} [CommRing B] [Algebra R₀ B] (p : Lie.AffinePoints H B) :
    p⁻¹ ≫ β.hom.hom = (p ≫ β.hom.hom)⁻¹ :=
  map_inv (H.affinePointsTarget β (CommAlgCat.of R₀ B)) p

theorem iterate_comp_hom {B : Type u} [CommRing B] [Algebra R₀ B] (n : ℕ)
    (p : Lie.AffinePoints H B) :
    (H.affinePointsTarget β (CommAlgCat.of R₀ B))^[n + 1] p =
      (H.affinePointsTarget β (CommAlgCat.of R₀ B))^[n] p ≫ β.hom.hom := by
  rw [Function.iterate_succ_apply', affinePointsTarget_apply]

/-- Iterates of the twisted endomorphism. -/
theorem twist_iterate {B : Type u} [CommRing B] [Algebra R₀ B] (c : Lie.AffinePoints H B)
    (n : ℕ) (p : Lie.AffinePoints H B) :
    (twist H β c)^[n] p =
      (H.affinePointsTarget β (CommAlgCat.of R₀ B))^[n] p * (twistNorm H β c n)⁻¹ := by
  induction n with
  | zero => simp [twistNorm]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, iterate_comp_hom, twist, Lie.mul_comp_hom,
      inv_comp_hom, twistNorm, mul_inv_rev, mul_assoc]

/-- A twisted fixed point turns the twisted norm into an iterate. -/
theorem iterate_of_twisted {B : Type u} [CommRing B] [Algebra R₀ B] (c k : Lie.AffinePoints H B)
    (hk : k ≫ β.hom.hom = k * c) (n : ℕ) :
    (H.affinePointsTarget β (CommAlgCat.of R₀ B))^[n] k = k * twistNorm H β c n := by
  induction n with
  | zero => simp [twistNorm]
  | succ n ih =>
    rw [iterate_comp_hom, ih, Lie.mul_comp_hom, hk, twistNorm, mul_assoc]

theorem affineMap_comp_hom {A B : Type u} [CommRing A] [Algebra R₀ A] [CommRing B]
    [Algebra R₀ B] (f : A →ₐ[R₀] B) (p : Lie.AffinePoints H A) :
    Lie.affineMap H f (p ≫ β.hom.hom) = Lie.affineMap H f p ≫ β.hom.hom := by
  simp only [Lie.affineMap_apply, Category.assoc]

theorem affineMap_twistNorm {A B : Type u} [CommRing A] [Algebra R₀ A] [CommRing B]
    [Algebra R₀ B] (f : A →ₐ[R₀] B) (c : Lie.AffinePoints H A) (n : ℕ) :
    Lie.affineMap H f (twistNorm H β c n) = twistNorm H β (Lie.affineMap H f c) n := by
  induction n with
  | zero => simp [twistNorm]
  | succ n ih => rw [twistNorm, twistNorm, map_mul, affineMap_comp_hom, ih]

theorem affineMap_twist {A B : Type u} [CommRing A] [Algebra R₀ A] [CommRing B]
    [Algebra R₀ B] (f : A →ₐ[R₀] B) (c p : Lie.AffinePoints H A) :
    Lie.affineMap H f (twist H β c p) = twist H β (Lie.affineMap H f c) (Lie.affineMap H f p) := by
  rw [twist, twist, map_mul, map_inv, affineMap_comp_hom]

theorem affineMap_injective [IsAffineHom H.X.hom] {A B : Type u} [CommRing A] [Algebra R₀ A]
    [CommRing B] [Algebra R₀ B] (f : A →ₐ[R₀] B) (hf : Function.Injective f) :
    Function.Injective (Lie.affineMap H f) := by
  intro p q h
  apply (Lie.pointCoordinates H).injective
  apply AlgHom.ext
  intro a
  apply hf
  have h' := congrArg (Lie.pointCoordinates H) h
  rw [Lie.pointCoordinates_naturality, Lie.pointCoordinates_naturality] at h'
  exact DFunLike.congr_fun h' a

end Points

section Coordinates

variable {R₀ : CommRingCat.{u}} {H : GroupScheme (Spec R₀)} [IsAffineHom H.X.hom] (β : H ⟶ H)
  {R : Type u} [CommRing R] [Algebra R₀ R]

/-- The point with values in `B` of an `R`-algebra map out of `R ⊗ 𝒪(H)`. -/
def pointOf {B : Type u} [CommRing B] [Algebra R B] [Algebra R₀ B] [IsScalarTower R₀ R B]
    (φ : R ⊗[R₀] Lie.coordinateAlgebra H →ₐ[R] B) : Lie.AffinePoints H B :=
  (Lie.pointCoordinates H).symm
    ((AlgHom.liftEquiv R₀ R (Lie.coordinateAlgebra H) B).symm φ)

theorem pointOf_injective {B : Type u} [CommRing B] [Algebra R B] [Algebra R₀ B]
    [IsScalarTower R₀ R B] :
    Function.Injective (pointOf (H := H) (R := R) (B := B)) := by
  intro φ ψ h
  exact (AlgHom.liftEquiv R₀ R (Lie.coordinateAlgebra H) B).symm.injective
    ((Lie.pointCoordinates H).symm.injective h)

theorem pointOf_liftEquiv {B : Type u} [CommRing B] [Algebra R B] [Algebra R₀ B]
    [IsScalarTower R₀ R B] (p : Lie.AffinePoints H B) :
    pointOf (H := H) (R := R)
      (AlgHom.liftEquiv R₀ R (Lie.coordinateAlgebra H) B (Lie.pointCoordinates H p)) = p := by
  simp [pointOf]

theorem pointOf_comp {B B' : Type u} [CommRing B] [Algebra R B] [Algebra R₀ B]
    [IsScalarTower R₀ R B] [CommRing B'] [Algebra R B'] [Algebra R₀ B'] [IsScalarTower R₀ R B']
    (ψ : R ⊗[R₀] Lie.coordinateAlgebra H →ₐ[R] B) (φ : B →ₐ[R] B') :
    pointOf (H := H) (φ.comp ψ) = Lie.affineMap H (φ.restrictScalars R₀) (pointOf ψ) := by
  apply (Lie.pointCoordinates H).injective
  rw [Lie.pointCoordinates_naturality, pointOf, pointOf, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  apply AlgHom.ext
  intro a
  rfl

/-- The point with values in `B` obtained from a point with values in `R`. -/
abbrev liftPt (c : Lie.AffinePoints H R) (B : Type u) [CommRing B] [Algebra R B] [Algebra R₀ B]
    [IsScalarTower R₀ R B] : Lie.AffinePoints H B :=
  Lie.affineMap H ((Algebra.ofId R B).restrictScalars R₀) c

omit [IsAffineHom H.X.hom] in
theorem affineMap_liftPt (c : Lie.AffinePoints H R) {B B' : Type u} [CommRing B] [Algebra R B]
    [Algebra R₀ B] [IsScalarTower R₀ R B] [CommRing B'] [Algebra R B'] [Algebra R₀ B']
    [IsScalarTower R₀ R B'] (φ : B →ₐ[R] B') :
    Lie.affineMap H (φ.restrictScalars R₀) (liftPt c B) = liftPt c B' := by
  rw [liftPt, liftPt, ← Lie.affineMap_comp]
  have h : (φ.restrictScalars R₀).comp ((Algebra.ofId R B).restrictScalars R₀) =
      (Algebra.ofId R B').restrictScalars R₀ := AlgHom.ext fun r => φ.commutes r
  rw [h]

omit [IsAffineHom H.X.hom] in
theorem liftPt_self (c : Lie.AffinePoints H R) : liftPt c R = c := by
  rw [liftPt, Algebra.ofId_self]
  exact Lie.affineMap_id H c

/-- The coordinate map of the twisted endomorphism on the base change `R ⊗ 𝒪(H)`. -/
def twistedMap (c : Lie.AffinePoints H R) :
    R ⊗[R₀] Lie.coordinateAlgebra H →ₐ[R] R ⊗[R₀] Lie.coordinateAlgebra H :=
  AlgHom.liftEquiv R₀ R (Lie.coordinateAlgebra H) _
    (Lie.pointCoordinates H (twist H β (liftPt c _) (pointOf (AlgHom.id R _))))

theorem pointOf_comp_twistedMap (c : Lie.AffinePoints H R) {B : Type u} [CommRing B]
    [Algebra R B] [Algebra R₀ B] [IsScalarTower R₀ R B]
    (φ : R ⊗[R₀] Lie.coordinateAlgebra H →ₐ[R] B) :
    pointOf (φ.comp (twistedMap β c)) = twist H β (liftPt c B) (pointOf φ) := by
  rw [pointOf_comp, twistedMap, pointOf_liftEquiv, affineMap_twist, affineMap_liftPt,
    ← pointOf_comp, AlgHom.comp_id]

theorem pointOf_comp_twistedMap_pow (c : Lie.AffinePoints H R) {B : Type u} [CommRing B]
    [Algebra R B] [Algebra R₀ B] [IsScalarTower R₀ R B]
    (φ : R ⊗[R₀] Lie.coordinateAlgebra H →ₐ[R] B) (n : ℕ) :
    pointOf (φ.comp (twistedMap β c ^ n)) = (twist H β (liftPt c B))^[n] (pointOf φ) := by
  induction n with
  | zero =>
    rw [pow_zero, Function.iterate_zero_apply]
    rfl
  | succ n ih =>
    rw [pow_succ, Function.iterate_succ_apply', ← ih, ← pointOf_comp_twistedMap]
    rfl

/-- The ideal of the fixed locus of the twisted coordinate map. -/
def fixedIdeal (c : Lie.AffinePoints H R) : Ideal (R ⊗[R₀] Lie.coordinateAlgebra H) :=
  Ideal.span (Set.range fun a => twistedMap β c a - a)

theorem fixedIdeal_le_ker_iff (c : Lie.AffinePoints H R) {B : Type u} [CommRing B] [Algebra R B]
    (φ : R ⊗[R₀] Lie.coordinateAlgebra H →ₐ[R] B) :
    (∀ a ∈ fixedIdeal β c, φ a = 0) ↔ φ.comp (twistedMap β c) = φ := by
  constructor
  · intro h
    apply AlgHom.ext
    intro a
    have ha := h _ (Ideal.subset_span ⟨a, rfl⟩)
    rw [map_sub, sub_eq_zero] at ha
    exact ha
  · intro h a ha
    have hle : fixedIdeal β c ≤ RingHom.ker φ := by
      apply Ideal.span_le.mpr
      rintro _ ⟨b, rfl⟩
      change φ (twistedMap β c b - b) = 0
      rw [map_sub, sub_eq_zero]
      exact DFunLike.congr_fun h b
    exact hle ha

end Coordinates

section Lift

variable {R₀ : CommRingCat.{u}} {H : GroupScheme (Spec R₀)} [IsAffineHom H.X.hom] (β : H ⟶ H)

/-- **Henselian lifting of twisted fixed points.** Let `H` be a smooth affine group scheme over
`R₀` and `β` an endomorphism of `H` whose `m`-th iterate is the identity on all points. Let `R`
be a Noetherian Henselian local `R₀`-algebra in which `m` is a unit, `c` a point of `H` with
values in `R`, and `B` an `R`-algebra into which `R` injects. If a point `k` of `H` with values
in `B` satisfies `β(k) = k c`, then for every surjection of `R` onto a field `K` and every
`R`-algebra map `ψ : B → K` there is a point `k'` with values in `R` such that `β(k') = k' c`
and `k'` and `k` have the same image with values in `K`. -/
theorem exists_twisted_fixed_lift [Smooth H.X.hom] {m : ℕ} [NeZero m]
    (hβ : ∀ (A : CommAlgCat.{u} R₀) (p : H.affinePoints A),
      (H.affinePointsTarget β A)^[m] p = p)
    {R : Type u} [CommRing R] [Algebra R₀ R] [HenselianLocalRing R] [IsNoetherianRing R]
    (hm : IsUnit (m : R)) (c : Lie.AffinePoints H R)
    {B : Type u} [CommRing B] [Algebra R B] [Algebra R₀ B] [IsScalarTower R₀ R B]
    (hB : Function.Injective (algebraMap R B))
    {K : Type u} [Field K] [Algebra R K] [Algebra R₀ K] [IsScalarTower R₀ R K]
    (hK : Function.Surjective (algebraMap R K)) (ψ : B →ₐ[R] K)
    (k : Lie.AffinePoints H B) (hk : k ≫ β.hom.hom = k * liftPt c B) :
    ∃ k' : Lie.AffinePoints H R, k' ≫ β.hom.hom = k' * c ∧
      liftPt k' K = Lie.affineMap H (ψ.restrictScalars R₀) k := by
  classical
  let S := R ⊗[R₀] Lie.coordinateAlgebra H
  let T := twistedMap β c
  -- The twisted norm of `c` is trivial.
  have hnorm : twistNorm H β c m = 1 := by
    have h := iterate_of_twisted β (liftPt c B) k hk m
    rw [hβ (CommAlgCat.of R₀ B) k, left_eq_mul] at h
    apply affineMap_injective ((Algebra.ofId R B).restrictScalars R₀) hB
    rw [map_one, affineMap_twistNorm]
    exact h
  -- The `m`-th power of the twisted coordinate map is the identity.
  have hTm : T ^ m = 1 := by
    apply pointOf_injective (H := H) (R := R) (B := S)
    have h := pointOf_comp_twistedMap_pow β c (AlgHom.id R S) m
    rw [AlgHom.id_comp] at h
    change pointOf (T ^ m) = pointOf (AlgHom.id R S)
    rw [h, twist_iterate, hβ (CommAlgCat.of R₀ S), ← affineMap_twistNorm, hnorm, map_one,
      inv_one, mul_one]
  have hTpow (n : ℕ) : T ^ n = T ^ (n % m) := pow_eq_pow_mod n hTm
  -- Invariance under `T` gives invariance under all powers.
  have hinv {B' : Type u} [CommRing B'] [Algebra R B'] (φ : S →ₐ[R] B')
      (hφ : φ.comp T = φ) (n : ℕ) : φ.comp (T ^ n) = φ := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ']
      change (φ.comp T).comp (T ^ n) = φ
      rw [hφ, ih]
  -- The cyclic group acting through powers of `T`.
  let Θ := Multiplicative (ZMod m)
  let σ : Θ → S →ₐ[R] S := fun t => T ^ (Multiplicative.toAdd t).val
  have hσ : ∀ s t x, σ t (σ s x) = σ (s * t) x := by
    intro s t x
    change (T ^ (Multiplicative.toAdd t).val * T ^ (Multiplicative.toAdd s).val) x =
      (T ^ (Multiplicative.toAdd (s * t)).val) x
    rw [← pow_add, toAdd_mul, ZMod.val_add, ← hTpow, add_comm]
  have hcard : IsUnit (Fintype.card Θ : R) := by
    rw [Fintype.card_multiplicative, ZMod.card]
    exact hm
  have hσ_gen {B' : Type u} [CommRing B'] [Algebra R B'] (φ : S →ₐ[R] B')
      (hφ : ∀ t x, φ (σ t x) = φ x) : φ.comp T = φ := by
    have h := hφ (Multiplicative.ofAdd 1)
    apply AlgHom.ext
    intro x
    have hx := h x
    change φ ((T ^ (1 : ZMod m).val) x) = φ x at hx
    rwa [ZMod.val_one_eq_one_mod, ← hTpow, pow_one] at hx
  -- The fixed locus.
  let J := fixedIdeal β c
  let Q := S ⧸ J
  have hmkT : (Ideal.Quotient.mkₐ R J).comp T = Ideal.Quotient.mkₐ R J := by
    rw [← fixedIdeal_le_ker_iff]
    intro a ha
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ha
  have : Algebra.Smooth R₀ (Lie.coordinateAlgebra H) :=
    Diagonalizable.FixedSubgroupSmoothAlgebraBridge.coordinateAlgebra_smooth H
  have hSsmooth : Algebra.Smooth R S := inferInstance
  have : Algebra.FormallySmooth R Q := by
    apply Algebra.FormallySmooth.of_comp_surjective
    intro B' _ _ I hI f
    let f' : S →ₐ[R] B' ⧸ I := f.comp (Ideal.Quotient.mkₐ R J)
    have hf' : ∀ t x, f' (σ t x) = f' x := by
      intro t x
      have h := hinv (Ideal.Quotient.mkₐ R J) hmkT (Multiplicative.toAdd t).val
      calc f' (σ t x) =
            f (((Ideal.Quotient.mkₐ R J).comp (T ^ (Multiplicative.toAdd t).val)) x) := rfl
        _ = f' x := by rw [h]; rfl
    obtain ⟨g, hg, hgσ⟩ := exists_invariant_lift hcard σ hσ I hI f' hf'
    have hgT : g.comp T = g := hσ_gen g hgσ
    refine ⟨Ideal.Quotient.liftₐ J g ((fixedIdeal_le_ker_iff β c g).mpr hgT), ?_⟩
    apply Ideal.Quotient.algHom_ext
    rw [AlgHom.comp_assoc, Ideal.Quotient.liftₐ_comp, hg]
  have : Algebra.FinitePresentation R Q := by
    have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing R S
    exact Algebra.FinitePresentation.quotient (IsNoetherian.noetherian J)
  have : Algebra.Smooth R Q := {}
  -- The residue point of `k` is fixed by the twisted coordinate map.
  let κ : Lie.AffinePoints H K := Lie.affineMap H (ψ.restrictScalars R₀) k
  let φK : S →ₐ[R] K := AlgHom.liftEquiv R₀ R (Lie.coordinateAlgebra H) K
    (Lie.pointCoordinates H κ)
  have hφK : φK.comp T = φK := by
    apply pointOf_injective
    rw [pointOf_comp_twistedMap, pointOf_liftEquiv, ← affineMap_liftPt c ψ, ← affineMap_twist]
    congr 1
    rw [twist, hk, mul_inv_cancel_right]
  let φQ : Q →ₐ[R] K := Ideal.Quotient.liftₐ J φK ((fixedIdeal_le_ker_iff β c φK).mpr hφK)
  obtain ⟨τ, hτ⟩ := CommutativeAlgebra.HenselianSections.exists_lift_of_smooth hK φQ
  let φR : S →ₐ[R] R := τ.comp (Ideal.Quotient.mkₐ R J)
  have hφR : φR.comp T = φR := by
    change τ.comp ((Ideal.Quotient.mkₐ R J).comp T) = _
    rw [hmkT]
  refine ⟨pointOf φR, ?_, ?_⟩
  · have h := pointOf_comp_twistedMap β c φR
    rw [hφR, liftPt_self, twist] at h
    exact (mul_inv_eq_iff_eq_mul.mp h.symm)
  · change Lie.affineMap H ((Algebra.ofId R K).restrictScalars R₀) (pointOf φR) = κ
    rw [← pointOf_comp]
    have h : (Algebra.ofId R K).comp φR = φK := by
      change ((Algebra.ofId R K).comp τ).comp (Ideal.Quotient.mkₐ R J) = φK
      rw [hτ, Ideal.Quotient.liftₐ_comp]
    rw [h, pointOf_liftEquiv]

end Lift

end Langlands.GroupScheme.TwistedFixed
