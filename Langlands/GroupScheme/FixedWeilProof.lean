import Langlands.GroupScheme.FixedWeil
import Langlands.GroupScheme.CorepresentedInvolutionFixed
import Langlands.RingTheory.WeilRestriction.Smooth

/-! # Smooth affine groups for the diagonal fixed Weil functor -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

namespace Langlands.GroupScheme.FixedWeil

section FixedAlgebra

variable {R D : Type u} [CommRing R] [CommRing D] [Algebra R D]
  {W : Type v} [Group W] [Finite W] (θ : W → D →ₐ[R] D)

omit [Group W] in
/-- A finite set of generators of the algebra suffices for all the fixed equations. -/
private theorem exists_fixedIdeal [Algebra.FiniteType R D] :
    ∃ J : Ideal D, J.FG ∧ ∀ (C : Type u) [CommRing C] [Algebra R C] (f : D →ₐ[R] C),
      J ≤ RingHom.ker f.toRingHom ↔ ∀ w, f.comp (θ w) = f := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := R) (A := D)
  let r : W × ↥s → D := fun p => θ p.1 p.2 - p.2.val
  refine ⟨Ideal.span (Set.range r), Submodule.fg_span (Set.finite_range r), ?_⟩
  intro C _ _ f
  rw [Ideal.span_le]
  constructor
  · intro h w
    apply AlgHom.ext_of_adjoin_eq_top hs
    intro a ha
    have e : f (θ w a - a) = 0 := h ⟨(w, ⟨a, ha⟩), rfl⟩
    rwa [map_sub, sub_eq_zero] at e
  · rintro h _ ⟨⟨w, a⟩, rfl⟩
    change f (θ w a - a.val) = 0
    rw [map_sub, sub_eq_zero]
    exact AlgHom.congr_fun (h w) a.val

omit [Group W] [Finite W] in
/-- A normalized average of algebra maps agreeing modulo a square-zero ideal is
multiplicative. The cross terms vanish even when subtracting the average itself. -/
private theorem average_mul {C : Type u} [CommRing C] [Algebra R C]
    [Fintype W] (I : Ideal C) (hI : I ^ 2 = ⊥) (g : W → D →ₐ[R] C)
    (c : C) (hc : ∀ x : C, c * (Fintype.card W • x) = x)
    (k : D → C) (hk : ∀ x, k x = c * ∑ w, g w x)
    (hd : ∀ w x, g w x - k x ∈ I) (x y : D) : k (x * y) = k x * k y := by
  have he (w : W) : g w (x * y) = g w x * k y + k x * g w y - k x * k y := by
    have h : (g w x - k x) * (g w y - k y) ∈ I ^ 2 := by
      rw [pow_two]
      exact Ideal.mul_mem_mul (hd w x) (hd w y)
    rw [hI, Ideal.mem_bot] at h
    rw [map_mul]
    linear_combination h
  rw [hk (x * y)]
  simp only [he, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [mul_sub, hc, mul_add, ← mul_assoc, ← hk, mul_left_comm c, ← hk, add_sub_cancel_right]

/-- Smoothness of the fixed quotient for a finite action on smooth affine coordinates.
The multiplication law is written contravariantly. -/
theorem exists_smooth_fixedIdeal [Algebra.Smooth R D]
    (hm : ∀ s t x, θ t (θ s x) = θ (s * t) x) (hn : IsUnit (Nat.card W : R)) :
    ∃ J : Ideal D, Algebra.Smooth R (D ⧸ J) ∧
      ∀ (C : Type u) [CommRing C] [Algebra R C] (f : D →ₐ[R] C),
        J ≤ RingHom.ker f.toRingHom ↔ ∀ w, f.comp (θ w) = f := by
  classical
  obtain ⟨J, hfg, hJ⟩ := exists_fixedIdeal θ
  refine ⟨J, ⟨?_, Algebra.FinitePresentation.quotient hfg⟩, hJ⟩
  let := Fintype.ofFinite W
  rw [Nat.card_eq_fintype_card] at hn
  let q := Ideal.Quotient.mkₐ R J
  have hq : ∀ w, q.comp (θ w) = q := by
    apply (hJ _ q).mp
    change J ≤ RingHom.ker (Ideal.Quotient.mk J)
    rw [Ideal.mk_ker]
  refine Algebra.FormallySmooth.of_comp_surjective fun C _ _ I hI f => ?_
  let π := Ideal.Quotient.mkₐ R I
  obtain ⟨g₀, hg₀⟩ := Algebra.FormallySmooth.exists_lift I ⟨2, hI⟩ (f.comp q)
  change π.comp g₀ = f.comp q at hg₀
  let g (w : W) := g₀.comp (θ w)
  have hg (w : W) (x : D) : π (g w x) = f (q x) := by
    change (π.comp g₀) (θ w x) = _
    rw [hg₀, AlgHom.comp_apply]
    exact congrArg f (AlgHom.congr_fun (hq w) x)
  let n : Cˣ := Units.map (algebraMap R C).toMonoidHom hn.unit
  let c : C := ↑n⁻¹
  have hc (x : C) : c * (Fintype.card W • x) = x := by
    have h : (n : C) = (Fintype.card W : C) := by
      change algebraMap R C (hn.unit : R) = _
      rw [hn.unit_spec, map_natCast]
    rw [nsmul_eq_mul, ← mul_assoc, ← h, n.inv_mul, one_mul]
  let k (x : D) := c * ∑ w, g w x
  have hk (x : D) : π (k x) = f (q x) := by
    simp only [k, map_mul, map_sum, hg, Finset.sum_const, Finset.card_univ]
    rw [← hg 1, ← map_nsmul, ← map_mul, hc]
  have hd (w : W) (x : D) : g w x - k x ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk R,
      map_sub, hg, hk, sub_self]
  let a : D →ₐ[R] C :=
    { toFun := k
      map_one' := by simp only [k, map_one, Finset.sum_const, Finset.card_univ, hc]
      map_zero' := by simp [k]
      map_add' := by intros; simp only [k, map_add, Finset.sum_add_distrib, mul_add]
      map_mul' := average_mul I hI g c hc k (fun _ => rfl) hd
      commutes' := by
        intro r
        simp only [k, AlgHom.commutes, Finset.sum_const, Finset.card_univ, hc] }
  have ha : J ≤ RingHom.ker a.toRingHom := by
    apply (hJ _ a).mpr
    intro s
    apply AlgHom.ext
    intro x
    change c * ∑ t, g₀ (θ t (θ s x)) = c * ∑ t, g₀ (θ t x)
    simp only [hm]
    exact congrArg (c * ·) (Equiv.sum_comp (Equiv.mulLeft s) (fun t => g₀ (θ t x)))
  let b := Ideal.Quotient.liftₐ J a ha
  have hb : b.comp q = a := Ideal.Quotient.liftₐ_comp _ _ _
  refine ⟨b, ?_⟩
  apply Ideal.Quotient.algHom_ext R
  change (π.comp b).comp q = f.comp q
  rw [AlgHom.comp_assoc, hb]
  exact AlgHom.ext hk

end FixedAlgebra

open Corepresented

section Corepresentation

variable {S : CommRingCat.{u}} {F : CommAlgCat.{u} S ⥤ GrpCat.{u}} {D : CommAlgCat.{u} S}
  (e : (F ⋙ forget GrpCat).CorepresentableBy D)

/-- The point comparison of a corepresented group scheme, as a natural isomorphism. -/
private def comparison : affinePointFunctor (groupScheme F e) ≅ F :=
  NatIso.ofComponents (fun A => (affinePointsEquiv F e A).toGrpIso) (by
    intro A C f
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    exact affinePointsEquiv_naturality F e f x)

/-- Use the action on the universal point to give equations for a fixed subfunctor. -/
private theorem exists_cut [Algebra.Smooth S D] {W : Type v} [Group W] [Finite W]
    (a : W → (F ⟶ F)) (H : ∀ A, Subgroup (F.obj A))
    (hm : ∀ s t A (x : F.obj A), (a s).app A ((a t).app A x) = (a (s * t)).app A x)
    (hf : ∀ A (x : F.obj A), x ∈ H A ↔ ∀ w, (a w).app A x = x)
    (hn : IsUnit (Nat.card W : S)) :
    ∃ J : Ideal D, Algebra.Smooth S (D ⧸ J) ∧ IsCutOutBy e H J := by
  let θ (w : W) := (endomorphismCoordinateMap e (a w)).hom
  have he (s t : W) (x : D) : θ t (θ s x) = θ (s * t) x := by
    have h := endomorphismCoordinateMap_comp e (a s) ((a t).app D (e.homEquiv (𝟙 D)))
    rw [hm] at h
    exact congrArg (fun f : D ⟶ D => f.hom x) h
  obtain ⟨J, hsm, hJ⟩ := exists_smooth_fixedIdeal θ he hn
  refine ⟨J, hsm, ?_⟩
  intro A x
  change x ∈ H A ↔ J ≤ RingHom.ker (e.homEquiv.symm x).hom.toRingHom
  rw [hf, hJ]
  apply forall_congr'
  intro w
  dsimp only [θ]
  rw [← CommAlgCat.hom_comp, endomorphismCoordinateMap_comp]
  exact ⟨fun h => congrArg (fun y => (e.homEquiv.symm y).hom) h,
    fun h => e.homEquiv.symm.injective (CommAlgCat.hom_ext h)⟩

end Corepresentation

variable {R B X : Type u} [CommRing R] [CommRing B] [Algebra R B] [AddCommGroup X]
  {W : Type v} [Group W] (ρ : W →* (B →ₐ[R] B)) (τ : W →* (X ≃ₗ[ℤ] X))

/-- Translate a character by acting on the cover and precomposing with the
inverse action on the character group. -/
private def translate (A : CommAlgCat.{u} (CommRingCat.of R)) (w : W) :
    (Multiplicative X →* (B ⊗[R] A)ˣ) →* (Multiplicative X →* (B ⊗[R] A)ˣ) where
  toFun χ := (Units.map (act ρ A w).toMonoidHom).comp (χ.comp
    (AddMonoidHom.toMultiplicative (τ w⁻¹).toAddEquiv.toAddMonoidHom))
  map_one' := by ext; simp
  map_mul' := by intros; ext; simp

/-- The diagonal action on the unrestricted functor. -/
private def diagonal (w : W) : unrestricted R B X ⟶ unrestricted R B X where
  app A := GrpCat.ofHom (translate ρ τ A w)
  naturality A C f := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro χ
    apply MonoidHom.ext
    intro m
    apply Units.ext
    let χ' : Multiplicative X →* (B ⊗[R] A)ˣ := χ
    exact (act_naturality ρ f w (χ' (.ofAdd (τ w⁻¹ m.toAdd)) : B ⊗[R] A)).symm

private theorem diagonal_mul (s t : W) (A : CommAlgCat.{u} (CommRingCat.of R))
    (χ : (unrestricted R B X).obj A) :
    (diagonal ρ τ s).app A ((diagonal ρ τ t).app A χ) = (diagonal ρ τ (s * t)).app A χ := by
  apply MonoidHom.ext
  intro m
  apply Units.ext
  let χ' : Multiplicative X →* (B ⊗[R] A)ˣ := χ
  change act ρ A s (act ρ A t (χ' (.ofAdd (τ t⁻¹ (τ s⁻¹ m.toAdd))) : B ⊗[R] A)) =
    act ρ A (s * t) (χ' (.ofAdd (τ (s * t)⁻¹ m.toAdd)) : B ⊗[R] A)
  rw [mul_inv_rev, map_mul, LinearEquiv.mul_apply]
  unfold act
  rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, map_mul]
  rfl

private theorem mem_iff_diagonal (A : CommAlgCat.{u} (CommRingCat.of R))
    (χ : (unrestricted R B X).obj A) :
    χ ∈ points ρ τ A ↔ ∀ w, (diagonal ρ τ w).app A χ = χ := by
  change Multiplicative X →* (B ⊗[R] A)ˣ at χ
  constructor
  · intro h w
    apply MonoidHom.ext
    intro m
    change Units.map (act ρ A w).toMonoidHom (χ (.ofAdd (τ w⁻¹ m.toAdd))) = χ m
    rw [← h w, ← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl
  · intro h w x
    have e := congrArg (fun f : Multiplicative X →* (B ⊗[R] A)ˣ => f (.ofAdd (τ w x))) (h w).symm
    change χ (.ofAdd (τ w x)) = Units.map (act ρ A w).toMonoidHom
      (χ (.ofAdd (τ w⁻¹ (τ w x)))) at e
    rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one] at e
    exact e

section Weil

open Langlands.Algebra

variable (R B X) [Module.Finite R B] [Module.Projective R B]

/-- Restricting the group algebra represents the unrestricted character functor. -/
private def weilCorepresentation [Algebra.FinitePresentation B (AddMonoidAlgebra B X)] :
    (unrestricted R B X ⋙ forget GrpCat).CorepresentableBy
      (CommAlgCat.of (CommRingCat.of R) (WeilRestriction R B (AddMonoidAlgebra B X))) where
  homEquiv {A} := ConcreteCategory.homEquiv.trans <|
    (WeilRestriction.homEquiv R B (AddMonoidAlgebra B X) A).trans <|
      (ConcreteCategory.homEquiv (X := Diagonalizable.algebra (CommRingCat.of B) X)
        (Y := (AffineWeil.tensorFunctor R B).obj A)).symm.trans <|
          (Diagonalizable.grpCorepresentation (CommRingCat.of B) X).homEquiv
  homEquiv_comp := by
    intro A C f g
    apply MonoidHom.ext
    intro m
    apply Units.ext
    exact AlgHom.congr_fun (WeilRestriction.homEquiv_comp g.hom f.hom)
      (AddMonoidAlgebra.single m.toAdd 1)

/-- For a finite free character group the source is a split torus, so the
finite projective restriction algebra is smooth. -/
private theorem exists_corepresentation [Module.Finite ℤ X] [Module.Free ℤ X] :
    ∃ D : CommAlgCat.{u} (CommRingCat.of R), Algebra.Smooth R D ∧
      Nonempty ((unrestricted R B X ⋙ forget GrpCat).CorepresentableBy D) := by
  classical
  let b := (Module.Free.chooseBasis ℤ X).equivFun.toAddEquiv
  have : Algebra.Smooth B (AddMonoidAlgebra B X) :=
    (smooth_groupScheme_iff (e := Diagonalizable.grpCorepresentation (CommRingCat.of B) X)).mp
      (Diagonalizable.isSplitTorus (CommRingCat.of B) b).smooth
  exact ⟨_, WeilRestriction.instSmooth R B (AddMonoidAlgebra B X),
    ⟨weilCorepresentation R B X⟩⟩

end Weil

/-- Retain commutativity of the point groups in the fixed functor. -/
private def commPointFunctor : CommAlgCat.{u} (CommRingCat.of R) ⥤ CommGrpCat.{u} where
  obj A := CommGrpCat.of (points ρ τ A)
  map f := CommGrpCat.ofHom (map ρ τ f)
  map_id A := by
    apply CommGrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    exact ConcreteCategory.congr_hom ((pointFunctor ρ τ).map_id A) x
  map_comp f g := by
    apply CommGrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    exact ConcreteCategory.congr_hom ((pointFunctor ρ τ).map_comp f g) x

/-- The Weil restriction of the split torus and its diagonal fixed subgroup
are smooth affine commutative group schemes, with the prescribed inclusion. -/
theorem representation : RepresentationStatement.{u, v} := by
  intro R B X _ _ _ _ W _ ρ τ _ _ _ _ _ hn
  obtain ⟨D, hD, ⟨e⟩⟩ := exists_corepresentation R B X
  obtain ⟨I, hI, hcut⟩ := exists_cut e (diagonal ρ τ) (points ρ τ)
    (diagonal_mul ρ τ) (mem_iff_diagonal ρ τ) hn
  let U := commGroupScheme (AffineWeil.tensorFunctor R B ⋙
    Diagonalizable.commFunctor (CommRingCat.of B) X) e
  let J := commGroupScheme (commPointFunctor ρ τ) (cutCorepresentableBy hcut)
  refine ⟨U, J, cutHom hcut, comparison e, comparison (cutCorepresentableBy hcut),
    ?_, (smooth_groupScheme_iff (e := e)).mpr hD, ?_, smooth_cutGroupScheme hcut,
    isClosedImmersion_cutHom hcut, ?_⟩
  · change IsAffine (Spec (CommRingCat.of D))
    infer_instance
  · change IsAffine (Spec (CommRingCat.of (D ⧸ I)))
    infer_instance
  · intro A x
    exact groupSchemeMap_affinePoints (cutCorepresentableBy hcut) e (cutInclusion hcut) x

end Langlands.GroupScheme.FixedWeil
