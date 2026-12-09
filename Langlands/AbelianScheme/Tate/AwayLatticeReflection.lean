import Langlands.AbelianScheme.Tate.PrimeToPIntegralLatticeReflection
import Langlands.AbelianScheme.PrimeToP
import Langlands.AbelianScheme.PolarizedFiniteLevel.PolarizationDoublingDivisionProof
import Langlands.AbelianScheme.Tate.ConnectedTorsionDetection
import Langlands.AbelianScheme.Tate.IntegralReflectionAlgebra
import Langlands.AbelianScheme.Tate.MultiplicativeIndex

/-! # Integral reflection from prime-to-`p` Tate modules -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

namespace Langlands.GroupScheme.Tate

variable {S : Scheme.{u}} (G : Grp (Over S)) [IsCommMonObj G.X] (T : Over S)
    (p : ℕ) [Fact p.Prime]

private theorem away_eq_zero_of_nsmul_eq_zero {n : ℕ} (hn : 0 < n)
    {x : Away G T p} (hx : n • x = 0) : x = 0 := by
  let k := n.factorization p
  let d := n / p ^ k
  have hnd : p ^ k * d = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
  have hd : d.Coprime p := (Nat.coprime_ordCompl (Fact.out : p.Prime) hn.ne').symm
  have hdpos : 0 < d := Nat.pos_of_mul_pos_left (hnd.symm ▸ hn)
  have hdX : d • x = 0 := by
    have hpow : p ^ k • (d • x) = 0 := by
      rw [smul_smul, hnd, hx]
    apply Subtype.ext
    funext j
    let ev := evaluation G T (fun i => i.Coprime p) j
    change ev (d • x) = 0
    have h1 : p ^ k • ev (d • x) = 0 := by
      rw [← map_nsmul, hpow, map_zero]
    have h2 := level_nsmul_eq_zero G T j.val (ev (d • x))
    have hcop : Nat.gcd (p ^ k) j.val = 1 := j.property.2.symm.pow_left k
    have horder : addOrderOf (ev (d • x)) ∣ 1 := by
      rw [← hcop]
      exact Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero h1)
        (addOrderOf_dvd_of_nsmul_eq_zero h2)
    exact AddMonoid.addOrderOf_eq_one_iff.mp (Nat.dvd_one.mp horder)
  exact integral_nsmul_injective (P := fun i => i.Coprime p)
    (fun {_ _} hi hj => hi.mul_left hj) G T ⟨d, hdpos, hd⟩
    (hdX.trans (smul_zero d).symm)

/-- In the prime-to-`p` tower, the integral families embed in their rationalization. -/
theorem away_toRational_injective :
    Function.Injective (toRational G T (fun i => i.Coprime p)) := by
  let : IsLocalizedModule (nonZeroDivisors ℤ) (toRational G T (fun i => i.Coprime p)) :=
    IsLocalization.tensorProduct_isLocalizedModule (nonZeroDivisors ℤ) ℚ
  intro x y hxy
  obtain ⟨c, hc⟩ := IsLocalizedModule.exists_of_eq (S := nonZeroDivisors ℤ) hxy
  rw [← sub_eq_zero]
  apply away_eq_zero_of_nsmul_eq_zero G T p
    (Int.natAbs_pos.mpr (nonZeroDivisors.coe_ne_zero c))
  apply natAbs_nsmul_eq_zero.mpr
  rw [smul_sub, sub_eq_zero]
  exact hc

end Langlands.GroupScheme.Tate

namespace Langlands.AbelianScheme.Tate

open GroupScheme.Tate (Index)

variable {S : Scheme.{u}} {p : ℕ}

local notation "Away" => (fun k : ℕ => Nat.Coprime k p)

/-- Every chosen prime-to-`p` torsion coordinate at an algebraically closed point
extends to a coherent prime-to-`p` family. -/
theorem away_evaluation_surjective_at (A : AbelianScheme S)
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (s : Spec (CommRingCat.of Ω) ⟶ S)
    (n : Index Away) :
    Function.Surjective (evaluation A (Over.mk s) Away n) := by
  have hfull := GroupScheme.Tate.full_evaluation_surjective_of_pow A.toGrp (Over.mk s)
    (by
      intro k hk y
      have h := GroupScheme.multiplicationIsogeny S A.toGrp A.smooth A.proper
        A.geometricallyConnected (k : ℤ) (Nat.cast_ne_zero.mpr hk.ne')
      obtain ⟨x, hx⟩ := h.pointsHom_surjective s y
      refine ⟨x, ?_⟩
      change x ≫ (GroupScheme.multiplication A.toGrp (k : ℤ)).hom.hom = y at hx
      simpa only [GroupScheme.points_multiplication, zpow_natCast] using hx)
    ⟨n.val, n.property.1, trivial⟩
  intro y
  obtain ⟨x, hx⟩ := hfull y
  exact ⟨GroupScheme.Tate.restrictAway A.toGrp (Over.mk s) p x, hx⟩

/-- Clearing a denominator of a localized Hom requires only one prime-to-`p` index. -/
theorem exists_primeToP_multiple [Fact p.Prime] {A B : AbelianScheme S} (f : HomP p A B) :
    ∃ (n : Index Away) (g : A ⟶ B), homToHomP p g = n.val • f := by
  let M := (Ideal.span {(p : ℤ)}).primeCompl
  have clear (m : Module ℤ (PrimeLocalIntegers p)) :
      letI := m
      ∀ r : PrimeLocalIntegers p ⊗[ℤ] (A ⟶ B),
        ∃ (g : A ⟶ B) (d : M), (d : ℤ) • r = 1 ⊗ₜ[ℤ] g := by
    rw [Subsingleton.elim m (Algebra.toModule : Module ℤ (PrimeLocalIntegers p))]
    let : Module ℤ (PrimeLocalIntegers p) := Algebra.toModule
    let : Module ℤ (PrimeLocalIntegers p ⊗[ℤ] (A ⟶ B)) := TensorProduct.instModule
    intro r
    let a := TensorProduct.mk ℤ (PrimeLocalIntegers p) (A ⟶ B) 1
    let : IsLocalizedModule M a :=
      IsLocalization.tensorProduct_isLocalizedModule M (PrimeLocalIntegers p)
    obtain ⟨⟨g, d⟩, hd⟩ := IsLocalizedModule.surj M a r
    refine ⟨g, d, ?_⟩
    rw [← int_smul_eq_zsmul (inferInstance : Module ℤ (PrimeLocalIntegers p ⊗[ℤ] (A ⟶ B)))]
    exact hd
  obtain ⟨g, d, hd⟩ := clear inferInstance f
  have hnd : (d : ℤ).natAbs.Coprime p := by
    have h := (PrimeLocalIntegers.mem_primeCompl_iff p (d : ℤ)).mp d.property
    rw [Int.natCast_dvd] at h
    exact ((Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).mpr h).symm
  let n : Index Away :=
    ⟨(d : ℤ).natAbs, Nat.pos_of_ne_zero (PrimeLocalIntegers.ne_zero_of_coprime p hnd), hnd⟩
  have hd' : (d : ℤ) • f = homToHomP p g := hd
  rcases Int.natAbs_eq (d : ℤ) with he | he
  · refine ⟨n, g, ?_⟩
    change homToHomP p g = (d : ℤ).natAbs • f
    rw [← natCast_zsmul, ← he, hd']
  · have hinv : ((d : ℤ).natAbs : ℤ) = -(d : ℤ) :=
      (neg_neg _).symm.trans (congrArg Neg.neg he.symm)
    refine ⟨n, -g, ?_⟩
    change homToHomP p (-g) = (d : ℤ).natAbs • f
    rw [map_neg, ← natCast_zsmul, hinv, neg_smul, hd']

/-- Localization at `p` is injective on the actual endomorphism ring. -/
theorem endToEndP_injective [Fact p.Prime] (A : AbelianScheme S) :
    Function.Injective (endToEndP p A) :=
  fun _ _ h => CategoryTheory.End.ext (homToHomP_injective p (congrArg CategoryTheory.End.asHom h))

/-- The rational away Tate action of a localized map carries the integral image
of its source into the integral image of its target at the given point. -/
def PreservesAwayIntegralImage [Fact p.Prime]
    {Ω : Type u} [Field Ω] (s : Spec (CommRingCat.of Ω) ⟶ S)
    {A B : AbelianScheme S} (f : HomP p A B) : Prop :=
  ∀ x : Integral A (Over.mk s) Away, ∃ y : Integral B (Over.mk s) Away,
    rationalHomMap (Over.mk s) Away (homPToHom0 p A B f)
        (GroupScheme.Tate.toRational A.toGrp (Over.mk s) Away x) =
      GroupScheme.Tate.toRational B.toGrp (Over.mk s) Away y

/-- An integral prime-to-`p` Tate image at one geometric point forces a localized
homomorphism to be actual. -/
theorem exists_homToHomP_eq_of_away_image [Fact p.Prime] [IsLocallyNoetherian S]
    [ConnectedSpace S] (htor : TorsionFiniteEtaleStatement.{u})
    (hu : ∀ n : Index Away, IsUnit (n.val : Γ(S, ⊤)))
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (s : Spec (CommRingCat.of Ω) ⟶ S)
    {A B : AbelianScheme S} (f : HomP p A B) (h : PreservesAwayIntegralImage s f) :
    ∃ g : A ⟶ B, homToHomP p g = f := by
  let T := Over.mk s
  obtain ⟨n, g, hg⟩ := exists_primeToP_multiple f
  have hgr : homToHom0 g = n.val • homPToHom0 p A B f := by
    simpa only [homPToHom0_homToHomP, map_nsmul] using congrArg (homPToHom0 p A B) hg
  have hmap (x : Integral A T Away) : ∃ y : Integral B T Away, map T Away g x = n.val • y := by
    obtain ⟨y, hy⟩ := h x
    refine ⟨y, GroupScheme.Tate.away_toRational_injective B.toGrp T p ?_⟩
    calc
      GroupScheme.Tate.toRational B.toGrp T Away (map T Away g x) =
          rationalHomMap T Away (homToHom0 g)
            (GroupScheme.Tate.toRational A.toGrp T Away x) := by
        rw [show homToHom0 g = Rationalization.ofHom g from rfl, rationalHomMap_ofHom]
        rfl
      _ = n.val • rationalHomMap T Away (homPToHom0 p A B f)
            (GroupScheme.Tate.toRational A.toGrp T Away x) := by
        rw [hgr, map_nsmul]
        rfl
      _ = GroupScheme.Tate.toRational B.toGrp T Away (n.val • y) := by
        rw [hy, map_nsmul]
  have hz (z : Level A T n.val) : GroupScheme.Tate.levelMap T (groupHom g) n.val z = 0 := by
    obtain ⟨x, rfl⟩ := away_evaluation_surjective_at A s n z
    obtain ⟨y, hy⟩ := hmap x
    change evaluation B T Away n (map T Away g x) = 0
    rw [hy, map_nsmul]
    exact GroupScheme.Tate.level_nsmul_eq_zero B.toGrp T n.val _
  have hker := kernel_comp_eq_one_of_levelMap_eq_zero htor s g n.val n.property.1 (hu n) hz
  let hni := multiplication_isIsogeny_of_isUnit A n.val (hu n)
  let g' : A ⟶ B := Additive.ofMul
    (GroupScheme.IsogenyFactorization.lift hni (groupHom g) hker)
  have hfac : (n.val • 𝟙 A) ≫ g' = g := by
    apply Additive.toMul.injective
    change groupHom (n.val • 𝟙 A) ≫ groupHom g' = groupHom g
    rw [groupHom_nsmul_id]
    exact GroupScheme.IsogenyFactorization.fac hni (groupHom g) hker
  have hng : n.val • g' = g := by
    simpa only [Preadditive.nsmul_comp, Category.id_comp] using hfac
  have hcancel : (n.val : PrimeLocalIntegers p) • homToHomP p g' =
      (n.val : PrimeLocalIntegers p) • f := by
    rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, ← map_nsmul, hng, hg]
  obtain ⟨v, hv⟩ := PrimeLocalIntegers.isUnit_natCast p n.property.2
  rw [← hv] at hcancel
  refine ⟨g', ?_⟩
  have h' := congrArg (fun r : HomP p A B => (↑v⁻¹ : PrimeLocalIntegers p) • r) hcancel
  simpa only [smul_smul, Units.inv_mul, one_smul] using h'

/-- A prime-to-`p` isomorphism identifying the two integral Tate lattices is an
actual abelian-scheme isomorphism. -/
theorem exists_iso_of_away_images [Fact p.Prime] [IsLocallyNoetherian S] [ConnectedSpace S]
    (htor : TorsionFiniteEtaleStatement.{u})
    (hu : ∀ n : Index Away, IsUnit (n.val : Γ(S, ⊤)))
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (s : Spec (CommRingCat.of Ω) ⟶ S)
    {A B : AbelianScheme S}
    (e : CoefficientExtension.of (R := PrimeLocalIntegers p) A ≅
      CoefficientExtension.of (R := PrimeLocalIntegers p) B)
    (hf : ∀ x : Integral A (Over.mk s) Away, ∃ y : Integral B (Over.mk s) Away,
      rationalHomMap (Over.mk s) Away (homPToHom0 p A B e.hom)
          (GroupScheme.Tate.toRational A.toGrp (Over.mk s) Away x) =
        GroupScheme.Tate.toRational B.toGrp (Over.mk s) Away y)
    (hg : ∀ y : Integral B (Over.mk s) Away, ∃ x : Integral A (Over.mk s) Away,
      rationalHomMap (Over.mk s) Away (homPToHom0 p B A e.inv)
          (GroupScheme.Tate.toRational B.toGrp (Over.mk s) Away y) =
        GroupScheme.Tate.toRational A.toGrp (Over.mk s) Away x) :
    ∃ i : A ≅ B, homToHomP p i.hom = e.hom ∧ homToHomP p i.inv = e.inv := by
  obtain ⟨f, hfe⟩ := exists_homToHomP_eq_of_away_image htor hu s e.hom hf
  obtain ⟨g, hge⟩ := exists_homToHomP_eq_of_away_image htor hu s e.inv hg
  have hfg : f ≫ g = 𝟙 A := by
    apply homToHomP_injective (p := p)
    rw [← compP_homToHomP, homToHomP_id, hfe, hge]
    exact e.hom_inv_id
  have hgf : g ≫ f = 𝟙 B := by
    apply homToHomP_injective (p := p)
    rw [← compP_homToHomP, homToHomP_id, hge, hfe]
    exact e.inv_hom_id
  exact ⟨⟨f, g, hfg, hgf⟩, hfe, hge⟩

#print axioms away_evaluation_surjective_at
#print axioms exists_primeToP_multiple
#print axioms homToHomP_injective
#print axioms endToEndP_injective
#print axioms exists_homToHomP_eq_of_away_image
#print axioms exists_iso_of_away_images

end Langlands.AbelianScheme.Tate

#print axioms Langlands.GroupScheme.Tate.away_eq_zero_of_nsmul_eq_zero
#print axioms Langlands.GroupScheme.Tate.away_toRational_injective
