import Langlands.AbelianScheme.ConnectedEtaleRationalHomDescentProof
import Langlands.AbelianScheme.Tate.AwayLatticeReflection

/-! # Étale descent of prime-local abelian-scheme homomorphisms -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped BigOperators

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace Langlands.AbelianScheme

open GroupScheme.Descent.EtaleCoverHomDescent
open ConnectedEtaleRationalHomDescent (point_eq_of_square)

variable {p : ℕ} [Fact p.Prime] {S : Scheme.{u}} {A B : AbelianScheme S}

private theorem exists_common_primeToP_multiple {I : Type u} [Finite I]
    {V : I → Scheme.{u}} {X Y : ∀ i, AbelianScheme (V i)}
    (e : ∀ i, HomP p (X i) (Y i)) :
    ∃ (N : ℕ) (_ : N.Coprime p) (φ : ∀ i, X i ⟶ Y i),
      ∀ i, homToHomP p (φ i) = N • e i := by
  classical
  let := Fintype.ofFinite I
  choose n hn φ hφ using fun i => Tate.exists_coprime_nsmul_eq p (e i)
  let N := ∏ i : I, n i
  have hN : N.Coprime p := by
    change (∏ i ∈ Finset.univ, n i).Coprime p
    exact Nat.coprime_prod_left_iff.mpr (fun i _ => hn i)
  have hd (i : I) : n i ∣ N := Finset.dvd_prod_of_mem n (Finset.mem_univ i)
  choose m hm using hd
  refine ⟨N, hN, fun i => m i • φ i, fun i => ?_⟩
  rw [map_nsmul, ← hφ i, smul_smul, mul_comm, ← hm i]

/-- Equality of prime-local homomorphisms can be checked on the members of an
étale covering family. -/
theorem eq_of_baseChangeHomP_family_eq (𝒰 : Scheme.Cover.{u} (Scheme.precoverage @Etale) S)
    {f g : HomP p A B} (h : ∀ i : 𝒰.I₀, baseChangeHomP p (𝒰.f i) f = baseChangeHomP p (𝒰.f i) g) :
    f = g := by
  obtain ⟨N, hN, r, hr⟩ := Tate.exists_coprime_nsmul_eq p (f - g)
  have hz (i : 𝒰.I₀) : (baseChange (𝒰.f i)).map r = 0 := by
    apply Tate.homToHomP_injective (p := p)
    rw [map_zero, ← baseChangeHomP_homToHomP, ← hr, map_nsmul, map_sub, h i, sub_self,
      nsmul_zero]
  have hrg : groupHom r = groupHom (0 : A ⟶ B) := by
    apply groupHom_ext 𝒰
    intro i
    change groupHom ((baseChange (𝒰.f i)).map r) = groupHom ((baseChange (𝒰.f i)).map 0)
    rw [hz i, Functor.map_zero]
  have hr0 : r = 0 := Additive.toMul.injective hrg
  have he : N • (f - g) = 0 := by rw [hr, hr0, map_zero]
  rw [← Nat.cast_smul_eq_nsmul (PrimeLocalIntegers p)] at he
  exact sub_eq_zero.mp ((PrimeLocalIntegers.isUnit_natCast p hN).smul_left_cancel.mp
    (he.trans (smul_zero _).symm))

section FiniteFamily

variable {I : Type u} [Finite I] {V : I → Scheme.{u}} [∀ i, IsLocallyNoetherian (V i)]
    (a : ∀ i, V i ⟶ S) (ha : ∀ i, Etale (a i))
    (hcov : ∀ s : S, ∃ (i : I) (t : V i), a i t = s)
    (e : ∀ i, HomP p ((baseChange (a i)).obj A) ((baseChange (a i)).obj B))

/-- The Čech square identity for prime-local homomorphisms on connected common tests. -/
def PrimeLocalizedEtaleHomCompatible : Prop :=
  ∀ (i j : I) (Z : Scheme.{u}) [IsLocallyNoetherian Z] [ConnectedSpace Z]
    (b : Z ⟶ V i) (c : Z ⟶ V j) (h : b ≫ a i = c ≫ a j),
      compP p _ _ _ (baseChangeHomP p b (e i))
        (homToHomP p (baseChangeSquareIso (a i) (a j) b c h B).hom) =
      compP p _ _ _ (homToHomP p (baseChangeSquareIso (a i) (a j) b c h A).hom)
        (baseChangeHomP p c (e j))

variable (he : PrimeLocalizedEtaleHomCompatible a e)

include ha hcov he in
private theorem exists_primeLocalizedEtaleHom :
    ∃ f : HomP p A B, ∀ i, baseChangeHomP p (a i) f = e i := by
  obtain ⟨N, hN, φ, hφ⟩ := exists_common_primeToP_multiple e
  have hact (i j : I) (Z : Scheme.{u}) [IsLocallyNoetherian Z] [ConnectedSpace Z]
      (b : Z ⟶ V i) (c : Z ⟶ V j) (h : b ≫ a i = c ≫ a j) :
      (baseChange b).map (φ i) ≫ (baseChangeSquareIso (a i) (a j) b c h B).hom =
        (baseChangeSquareIso (a i) (a j) b c h A).hom ≫ (baseChange c).map (φ j) := by
    apply Tate.homToHomP_injective (p := p)
    rw [← compP_homToHomP, ← compP_homToHomP, ← baseChangeHomP_homToHomP,
      ← baseChangeHomP_homToHomP, hφ i, hφ j, map_nsmul (baseChangeHomP p b),
      map_nsmul (baseChangeHomP p c)]
    simp only [← Nat.cast_smul_eq_nsmul (PrimeLocalIntegers p), map_smul,
      LinearMap.smul_apply, he i j Z b c h]
  let 𝒰 : Scheme.Cover.{u} (Scheme.precoverage @Etale) S :=
    Scheme.Cover.mkOfCovers I V a hcov ha
  let α : ∀ i : 𝒰.I₀, (GroupScheme.baseChange (𝒰.f i)).obj A.toGrp ⟶
      (GroupScheme.baseChange (𝒰.f i)).obj B.toGrp := fun i => groupHom (φ i)
  have hα : Compatible 𝒰 α := by
    intro Z i j x y hxy
    let : Etale (a j) := ha j
    exact point_eq_of_square (a i) (a j) (φ i) (φ j) (hact i j) x y hxy
  let F : A ⟶ B := Additive.ofMul (GroupScheme.Descent.EtaleCoverHomDescent.hom 𝒰 α hα)
  have hF (i : I) : (baseChange (a i)).map F = φ i :=
    Additive.toMul.injective (baseChange_hom 𝒰 α hα i)
  let n : (PrimeLocalIntegers p)ˣ := (PrimeLocalIntegers.isUnit_natCast p hN).unit
  refine ⟨(↑n⁻¹ : PrimeLocalIntegers p) • homToHomP p F, fun i => ?_⟩
  rw [map_smul, baseChangeHomP_homToHomP, hF i, hφ i,
    ← Nat.cast_smul_eq_nsmul (PrimeLocalIntegers p),
    ← (PrimeLocalIntegers.isUnit_natCast p hN).unit_spec]
  exact inv_smul_smul n (e i)

/-- Compatible prime-local maps on a finite étale covering family descend to a
prime-local map. One common denominator coprime to `p` suffices for the family. -/
def descendPrimeLocalizedEtaleHom : HomP p A B :=
  (exists_primeLocalizedEtaleHom a ha hcov e he).choose

/-- Pullback of the descended map recovers every local map. -/
theorem baseChangeHomP_descendPrimeLocalizedEtaleHom (i : I) :
    baseChangeHomP p (a i) (descendPrimeLocalizedEtaleHom a ha hcov e he) = e i :=
  (exists_primeLocalizedEtaleHom a ha hcov e he).choose_spec i

end FiniteFamily

#print axioms exists_common_primeToP_multiple
#print axioms eq_of_baseChangeHomP_family_eq
#print axioms exists_primeLocalizedEtaleHom
#print axioms descendPrimeLocalizedEtaleHom
#print axioms baseChangeHomP_descendPrimeLocalizedEtaleHom

end Langlands.AbelianScheme
