import Langlands.Shimura.PEL.HarrisKottwitzVirtualFrobeniusImage
import Langlands.AbelianScheme.PDivisibleGroupRelativeFrobenius

/-! # The image of one relative Frobenius on the abelian tower -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

namespace Langlands.Shimura.PEL.KottwitzPointCount.VirtualDieudonne

open AbelianScheme GroupScheme.HomScheme FiniteDieudonneRealization

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

private theorem one_tmul_surjective {R S M : Type} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] (h : Function.Surjective (algebraMap R S)) :
    Function.Surjective (fun m : M => (1 : S) ⊗ₜ[R] m) := by
  intro x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a+b, TensorProduct.tmul_add _ _ _⟩
  | tmul s m =>
    obtain ⟨r, rfl⟩ := h s
    refine ⟨r • m, ?_⟩
    dsimp only
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]
    (D : FiniteDieudonneRealization p k)
local notation "W" => WittVector p k
local notation "SpecK" => Spec (CommRingCat.of k)
local notation "Tower" => PDivisibleGroup (CommRingCat.of k) p

private theorem finite_step (hD : D.CompatibleWithFrobenius) (T : FinitePGroupScheme p k) :
    letI : Algebra k k := (frobenius k p).toAlgebra
    ∀ (h : (p : Γ(T.G.X.left, ⊤)) = 0) (f : T.G ⟶ (T.baseChange k).G),
      f.toMul.hom.hom.left ≫ pullback.fst T.G.X.hom (specBase k k) =
        T.G.X.left.iterateFrobenius (Fact.out : p.Prime) h 1 →
      Set.range (D.obj T).F = Set.range (D.mapHom T (T.baseChange k) f).val := by
  let := (frobenius k p).toAlgebra
  intro h f hf
  obtain ⟨e, -, he⟩ := hD
  obtain ⟨_, g, hg, hu⟩ := he T
  have hfg : f = g := by
    apply Additive.toMul.injective
    apply Grp.hom_ext
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · exact hf.trans hg.symm
    · exact (Over.w f.toMul.hom.hom).trans (Over.w g.toMul.hom.hom).symm
  subst f
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, hu x⟩
  · rintro _ ⟨y, rfl⟩
    obtain ⟨z, rfl⟩ := (e T).surjective y
    let : Algebra W W := (WittVector.map (algebraMap k k)).toAlgebra
    let : Module W W := Algebra.toModule
    have hw : Function.Surjective (algebraMap W W) := by
      change Function.Surjective (WittVector.map (frobenius k p))
      rw [← WittVector.frobenius_eq_map_frobenius]
      exact (WittVector.frobeniusEquiv p k).surjective
    obtain ⟨x, rfl⟩ := one_tmul_surjective hw z
    exact ⟨x, (hu x).symm⟩

theorem pull_post_iso {G H K : Tower} (f : G ⟶ H) (i : H ≅ K) :
    Set.range (D.pull (f ≫ i.hom)).val = Set.range (D.pull f).val := by
  change Set.range (D.homEquiv G K (f ≫ i.hom)).val = Set.range (D.homEquiv G H f).val
  have hs : Function.Surjective (D.homEquiv H K i.hom).val := by
    intro x
    refine ⟨(D.homEquiv K H i.inv).val x, ?_⟩
    rw [← LinearMap.comp_apply, ← D.homEquiv_comp, i.hom_inv_id, D.homEquiv_id]
    rfl
  rw [D.homEquiv_comp, LinearMap.coe_comp, hs.range_comp]

/-- Integral pullback attached to an abelian morphism via the tower realization. -/
def abelianPull {A B : AbelianScheme SpecK} (f : A ⟶ B) :=
  (D.pull ((pDivisibleGroupFunctor (CommRingCat.of k) p).map f)).val

/-- One step of relative Frobenius has precisely the integral `F` image. -/
theorem abelianPull_one (hD : D.CompatibleWithFrobenius)
    (hS : (p : Γ(SpecK, ⊤)) = 0) {φ : SpecK ⟶ SpecK} (hφ : φ = (SpecK).iterateFrobenius Fact.out hS 1)
    (A : AbelianScheme SpecK) :
    Set.range (D.system (A.pDivisibleGroup p)).limit.F =
      Set.range (abelianPull D (relativeFrobenius Fact.out hS 1 hφ A)) := by
  let : Algebra k k := (frobenius k p).toAlgebra
  have hbase : specBase k k = (SpecK).iterateFrobenius Fact.out hS 1 := by
    have hk : (p : CommRingCat.of k) = 0 := CharP.cast_eq_zero k p
    rw [Scheme.iterateFrobenius_Spec Fact.out _ hk]
    have he : frobenius k p = iterateFrobeniusOfPrime k Fact.out hk 1 := by
      ext a
      rw [frobenius_def, iterateFrobeniusOfPrime_apply, pow_one]
    exact congrArg (fun f : k →+* k => Spec.map (CommRingCat.ofHom f)) he
  have heq : φ = specBase k k := hφ.trans hbase.symm
  subst heq
  unfold abelianPull
  refine Eq.trans ?_ (pull_post_iso D ((pDivisibleGroupFunctor (CommRingCat.of k) p).map
    (relativeFrobenius Fact.out hS 1 hφ A)) (pDivisibleGroupBaseChangeIso (S := k) p A).symm)
  refine pull_range D (pDivisibleGroupRelativeFrobenius p hS 1 hbase A) 1 ?_
  exact finite_step D hD (level (A.pDivisibleGroup p) (1+1)) _ _
    (pDivisibleGroup_relativeFrobenius_fst p hS 1 hbase A (1+1))

end Langlands.Shimura.PEL.KottwitzPointCount.VirtualDieudonne
