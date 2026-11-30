import Langlands.AbelianScheme.ChevalleyQuotientTateSurjectiveStatement
import Langlands.AbelianScheme.AlgClosedIsogenyPointLifting
import Langlands.GroupScheme.SmoothMultiplicationEtale
import Langlands.GroupScheme.Lie.SurjectiveDifferentialProof
import Langlands.GroupScheme.Dynamic.BaseConnectedProof

/-! # Surjectivity of the `ℓ`-adic Tate module map of a Chevalley quotient -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.Tate.PrimeAdic

variable {S : Scheme.{u}} {G H : Grp (Over S)} [IsCommMonObj G.X] [IsCommMonObj H.X]
  (T : Over S) (p : ℕ) [Fact p.Prime] (f : G ⟶ H)

/-- One lifting step. Assume points lift along `f` and points of the kernel of `f` are
`p`-divisible in the kernel. Let `x` be a point of level `p ^ n` and `b` a point of level
`p ^ (n + 1)` with `f(x) = p · b`. Then some point `y` of level `p ^ (n + 1)` has `f(y) = b`
and `p · y = x`. -/
theorem exists_level_lift_succ
    (hlift : ∀ b : T ⟶ H.X, ∃ g : T ⟶ G.X, g ≫ f.hom.hom = b)
    (hdiv : ∀ x : T ⟶ G.X, x ≫ f.hom.hom = 1 →
      ∃ y : T ⟶ G.X, y ≫ f.hom.hom = 1 ∧ y ^ p = x)
    (n : ℕ) (x : Level G T (p ^ n)) (b : Level H T (p ^ (n + 1)))
    (hxb : levelMap T f (p ^ n) x = transition H T (pow_dvd_pow p (Nat.le_succ n)) b) :
    ∃ y : Level G T (p ^ (n + 1)), levelMap T f (p ^ (n + 1)) y = b ∧
      transition G T (pow_dvd_pow p (Nat.le_succ n)) y = x := by
  set xs : T ⟶ G.X := (Additive.toMul x).val with hxs_def
  set bs : T ⟶ H.X := (Additive.toMul b).val with hbs_def
  have hxs : xs ≫ f.hom.hom = bs ^ p := by
    have h1 := congrArg (fun z => Additive.toMul (toSection H T (p ^ n) z)) hxb
    have h2 := congrArg Additive.toMul (toSection_transition_succ H T p n b)
    simp only [toMul_nsmul] at h2
    exact h1.trans h2
  obtain ⟨g', hg'⟩ := hlift bs
  have hz : (g' ^ p * xs⁻¹) ≫ f.hom.hom = 1 := by
    rw [MonObj.mul_comp, MonObj.pow_comp, GrpObj.inv_comp, hg', hxs, mul_inv_cancel]
  obtain ⟨w, hw1, hwp⟩ := hdiv _ hz
  have hyp : (g' * w⁻¹) ^ p = xs := by
    rw [mul_pow, inv_pow, hwp, mul_inv_rev, inv_inv, mul_comm xs, mul_inv_cancel_left]
  have hmem : g' * w⁻¹ ∈ levelGroup G T (p ^ (n + 1)) := by
    rw [mem_levelGroup, pow_succ', pow_mul, hyp]
    exact (mem_levelGroup G T (p ^ n) xs).mp (Additive.toMul x).property
  refine ⟨Additive.ofMul ⟨g' * w⁻¹, hmem⟩, ?_, ?_⟩
  · apply toSection_injective H T (p ^ (n + 1))
    change Additive.ofMul ((g' * w⁻¹) ≫ f.hom.hom) = Additive.ofMul bs
    rw [MonObj.mul_comp, GrpObj.inv_comp, hg', hw1, inv_one, mul_one]
  · apply toSection_injective G T (p ^ n)
    rw [toSection_transition_succ]
    change p • Additive.ofMul (g' * w⁻¹) = Additive.ofMul xs
    rw [← ofMul_pow, hyp]

/-- If points lift along `f` and points of the kernel of `f` are `p`-divisible in the kernel,
the induced map of `p`-adic Tate modules is surjective. -/
theorem map_surjective_of_points
    (hlift : ∀ b : T ⟶ H.X, ∃ g : T ⟶ G.X, g ≫ f.hom.hom = b)
    (hdiv : ∀ x : T ⟶ G.X, x ≫ f.hom.hom = 1 →
      ∃ y : T ⟶ G.X, y ≫ f.hom.hom = 1 ∧ y ^ p = x) :
    Function.Surjective (map T p f) := by
  intro b
  have step : ∀ n (x : {x : Level G T (p ^ n) // levelMap T f (p ^ n) x = b.val n}),
      ∃ y : {y : Level G T (p ^ (n + 1)) // levelMap T f (p ^ (n + 1)) y = b.val (n + 1)},
        transition G T (pow_dvd_pow p (Nat.le_succ n)) y.val = x.val := by
    intro n x
    obtain ⟨y, hy, hyx⟩ := exists_level_lift_succ T p f hlift hdiv n x.val (b.val (n + 1))
      (x.property.trans (b.property n).symm)
    exact ⟨⟨y, hy⟩, hyx⟩
  have hzero : ∀ z : Level H T (p ^ 0), z = 0 := by
    intro z
    exact (one_nsmul z).symm.trans (level_nsmul_eq_zero H T (p ^ 0) z)
  let seq : ∀ n, {x : Level G T (p ^ n) // levelMap T f (p ^ n) x = b.val n} :=
    fun n => Nat.rec (motive := fun n => {x : Level G T (p ^ n) //
        levelMap T f (p ^ n) x = b.val n})
      ⟨0, (hzero _).trans (hzero _).symm⟩ (fun n x => Classical.choose (step n x)) n
  let a : Integral G T p := ⟨fun n => (seq n).val, fun n => Classical.choose_spec (step n (seq n))⟩
  refine ⟨a, ?_⟩
  apply Subtype.ext
  funext n
  exact (seq n).property

end Langlands.GroupScheme.Tate.PrimeAdic

namespace Langlands.AbelianScheme

open Langlands.GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- Over an algebraically closed field, every rational point of a smooth connected commutative
group scheme is divisible by every natural number that is nonzero in the field: multiplication
by such a number is étale, hence smooth, and the group is irreducible. -/
theorem exists_pow_eq_of_smooth_of_connected (K : Grp (Over (Spec (CommRingCat.of k))))
    [IsCommMonObj K.X] [Smooth K.X.hom] [ConnectedSpace K.X.left] {n : ℕ} (hn : (n : k) ≠ 0)
    (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ K.X) :
    ∃ y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ K.X, y ^ n = x := by
  have hunit : IsUnit ((n : ℕ) : Γ(Spec (CommRingCat.of k), ⊤)) := by
    simpa using (Ne.isUnit hn).map (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
  have : Etale (multiplication K (n : ℤ)).hom.hom.left := multiplication_etale_of_smooth K n hunit
  have : IrreducibleSpace K.X.left := DynamicBaseConnected.irreducibleSpace_of_finiteType K
  obtain ⟨y, hy⟩ := Lie.rationalPoints_surjective_of_smooth (multiplication K (n : ℤ))
    inferInstance x
  refine ⟨y, ?_⟩
  have h := points_multiplication K (n : ℤ) _ y
  rw [zpow_natCast] at h
  exact h.symm.trans hy

variable {G : CommGroupScheme (Spec (CommRingCat.of k))}
  {B : AbelianScheme (Spec (CommRingCat.of k))} (q : G ⟶ B.toCommGroupScheme)

/-- Points of a smooth connected scheme-theoretic kernel are divisible inside the kernel. -/
theorem exists_kernel_pow_eq (hK : Smooth (CommGroupScheme.kernel q).X.hom)
    (hc : ConnectedSpace (CommGroupScheme.kernel q).X.left) {n : ℕ} (hn : (n : k) ≠ 0)
    (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G.X)
    (hx : x ≫ (CommGroupScheme.groupHom q).hom.hom = 1) :
    ∃ y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G.X,
      y ≫ (CommGroupScheme.groupHom q).hom.hom = 1 ∧ y ^ n = x := by
  let e := GroupScheme.kernelPointsEquiv (CommGroupScheme.groupHom q)
    (Over.mk (𝟙 (Spec (CommRingCat.of k))))
  let x' := e.symm ⟨x, hx⟩
  have hx' : x' ≫ (GroupScheme.kernelι (CommGroupScheme.groupHom q)).hom.hom = x :=
    congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
  obtain ⟨y', hy'⟩ := exists_pow_eq_of_smooth_of_connected
    (CommGroupScheme.kernel q).toGrp hn x'
  refine ⟨y' ≫ (GroupScheme.kernelι (CommGroupScheme.groupHom q)).hom.hom,
    (e y').property, ?_⟩
  rw [← MonObj.pow_comp, hy', hx']

/-- Every rational point of the abelian variety lifts along the smooth surjection `q`. -/
theorem exists_point_lift_of_chevalleyQuotient (hsm : Smooth (CommGroupScheme.hom q))
    (hsurj : Surjective (CommGroupScheme.hom q))
    (b : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ B.X) :
    ∃ g : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G.X,
      g ≫ (CommGroupScheme.groupHom q).hom.hom = b := by
  obtain ⟨a, ha⟩ := exists_point_lift_of_locallyOfFiniteType_surjective
    (CommGroupScheme.hom q) b.left
  have haS : a ≫ G.X.hom = 𝟙 (Spec (CommRingCat.of k)) := by
    rw [← Over.w (CommGroupScheme.groupHom q).hom.hom, ← Category.assoc, ha]
    exact Over.w b
  exact ⟨Over.homMk a haS, Over.OverMorphism.ext ha⟩

/-- Right exactness of `ℓ`-adic Tate modules for a Chevalley quotient (SGA 7 IX 2.1.5–2.1.8). -/
theorem chevalleyQuotientTateSurjective : ChevalleyQuotientTateSurjectiveStatement.{u} := by
  intro k _ _ ℓ _ hℓ G B q hsm hsurj hKsm _ hKconn
  exact Tate.PrimeAdic.map_surjective_of_points _ ℓ _
    (exists_point_lift_of_chevalleyQuotient q hsm hsurj)
    (fun x hx => exists_kernel_pow_eq q hKsm hKconn hℓ x hx)

end Langlands.AbelianScheme
