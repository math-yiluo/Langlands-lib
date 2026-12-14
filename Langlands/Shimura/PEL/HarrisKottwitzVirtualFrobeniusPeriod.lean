import Langlands.Shimura.PEL.HarrisKottwitzVirtualFrobeniusStep
import Langlands.AbelianScheme.ConnectedEtaleRationalHomDescentProof
import Langlands.AbelianScheme.VirtualFrobeniusPower
import Langlands.AbelianScheme.PDivisibleGroupPrimeLocal

/-! # The integral image of virtual Frobenius -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.Shimura.PEL.KottwitzPointCount.VirtualDieudonne

open AbelianScheme AbelianScheme.ConnectedEtaleRationalHomDescent

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

private theorem relative_succ {p : ℕ} [Fact p.Prime] {S : Scheme.{0}}
    (hS : (p : Γ(S, ⊤)) = 0) {φ ψ : S ⟶ S} {n : ℕ}
    (hφ : φ = S.iterateFrobenius Fact.out hS n)
    (hψ : ψ = S.iterateFrobenius Fact.out hS 1)
    (h : ψ ≫ φ = S.iterateFrobenius Fact.out hS (n+1)) (A : AbelianScheme S) :
    relativeFrobenius Fact.out hS (n+1) h A =
      (relativeFrobenius Fact.out hS n hφ A ≫
        relativeFrobenius Fact.out hS 1 hψ ((baseChange φ).obj A)) ≫
        (baseChangeCompIso φ ψ A).inv := by
  let B := (baseChange φ).obj A
  let f := relativeFrobenius Fact.out hS n hφ A
  let g := relativeFrobenius Fact.out hS 1 hψ B
  let i := (baseChangeCompIso φ ψ A).inv
  let u := relativeFrobenius Fact.out hS (n+1) h A
  apply Additive.toMul.injective
  apply Grp.hom_ext
  apply Over.OverMorphism.ext
  change hom u = hom ((f ≫ g) ≫ i)
  apply pullback.hom_ext
  · change hom u ≫ pullback.fst A.X.hom (ψ ≫ φ) = hom ((f ≫ g) ≫ i) ≫ pullback.fst A.X.hom (ψ ≫ φ)
    rw [hom_comp, hom_comp, Category.assoc, hom_baseChangeCompIso_inv_fst,
      Category.assoc, ← Category.assoc (hom g), relativeFrobenius_fst Fact.out hS 1 hψ,
      ← Category.assoc, Scheme.comp_iterateFrobenius, Category.assoc,
      relativeFrobenius_fst Fact.out hS n hφ, relativeFrobenius_fst Fact.out hS (n+1) h,
      ← Scheme.iterateFrobenius_add, Nat.add_comm 1]
  · exact (Over.w (groupHom u).hom.hom).trans (Over.w (groupHom ((f ≫ g) ≫ i)).hom.hom).symm

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]
    (D : FiniteDieudonneRealization p k)
local notation "Rk" => CommRingCat.of k
local notation "SpecK" => Spec (CommRingCat.of k)
local notation "T" => pDivisibleGroupFunctor (CommRingCat.of k) p

private theorem comp_range {A B C E : AbelianScheme SpecK} (f : A ⟶ B) (g : B ⟶ C)
    (i : C ≅ E) : Set.range (abelianPull D ((f ≫ g) ≫ i.hom)) =
      (abelianPull D f) '' Set.range (abelianPull D g) := by
  unfold abelianPull
  simp only [Functor.map_comp]
  refine (pull_post_iso D ((T).map f ≫ (T).map g) ((T).mapIso i)).trans ?_
  rw [← Set.range_comp]
  apply congrArg Set.range
  exact funext fun x => DFunLike.congr_fun (D.homEquiv_comp ((T).map f) ((T).map g)) x

variable (hD : D.CompatibleWithFrobenius) (hS : (p : Γ(Spec (CommRingCat.of k), ⊤)) = 0)

include hD in
/-- The pullback image of any positive iterate equals the corresponding
semilinear Frobenius image on the integral module. -/
theorem abelianPull_period (n : ℕ) (hn : 0 < n) {φ : SpecK ⟶ SpecK}
    (hφ : φ = (SpecK).iterateFrobenius Fact.out hS n) (A : AbelianScheme SpecK) :
    Set.range ((D.system (A.pDivisibleGroup p)).limit.F^[n]) =
      Set.range (abelianPull D (relativeFrobenius Fact.out hS n hφ A)) := by
  induction n, hn using Nat.le_induction generalizing φ with
  | base => exact abelianPull_one D hD hS hφ A
  | succ n hn ih =>
    let b := (SpecK).iterateFrobenius Fact.out hS n
    let c := (SpecK).iterateFrobenius Fact.out hS 1
    have hb : c ≫ b = (SpecK).iterateFrobenius Fact.out hS (n+1) := by
      dsimp only [b, c]
      rw [← Scheme.iterateFrobenius_add, Nat.add_comm 1]
    have he : φ = c ≫ b := hφ.trans hb.symm
    subst he
    let f := relativeFrobenius Fact.out hS n (φ := b) rfl A
    let G := (D.system (A.pDivisibleGroup p)).limit
    let H := (D.system (((baseChange b).obj A).pDivisibleGroup p)).limit
    have hf : Function.Semiconj (abelianPull D f) H.F G.F := by
      exact (D.pull ((T).map f)).property.1
    rw [relative_succ hS (φ := b) (ψ := c) (n := n) rfl rfl hb]
    refine Eq.trans ?_ (comp_range D f (relativeFrobenius Fact.out hS 1 (φ := c) rfl _)
      (baseChangeCompIso b c A).symm).symm
    rw [← abelianPull_one D hD hS, ← Set.range_comp]
    change Set.range (G.F^[n+1]) = Set.range (abelianPull D f ∘ H.F)
    rw [show abelianPull D f ∘ H.F = G.F ∘ abelianPull D f from funext hf,
      Set.range_comp, ← ih (φ := b) rfl, ← Set.range_comp, Function.iterate_succ']

local notation "loc" => CoefficientExtension.of (R := PrimeLocalIntegers p)

/-- Integral pullback of a prime-local virtual Frobenius. -/
def virtualPull (n : ℕ) {φ : SpecK ⟶ SpecK} (hφ : φ = (SpecK).iterateFrobenius Fact.out hS n)
    (A : AbelianScheme SpecK) (e : loc ((baseChange φ).obj A) ≅ loc A) :=
  (D.pull ((primeLocalPDivisibleGroupFunctor Rk p).map
    ((virtualFrobeniusP φ hS n hφ e).asHom : loc A ⟶ loc A))).val

include hD in
theorem virtualPull_range (n : ℕ) (hn : 0 < n) {φ : SpecK ⟶ SpecK}
    (hφ : φ = (SpecK).iterateFrobenius Fact.out hS n) (A : AbelianScheme SpecK)
    (e : loc ((baseChange φ).obj A) ≅ loc A) :
    Set.range ((D.system (A.pDivisibleGroup p)).limit.F^[n]) =
      Set.range (virtualPull D hS n hφ A e) := by
  let f := relativeFrobenius Fact.out hS n hφ A
  let P := primeLocalPDivisibleGroupFunctor Rk p
  refine (abelianPull_period D hD hS n hn hφ A).trans ?_
  change Set.range (D.pull ((T).map f)).val = Set.range (D.pull
    (P.map ((homToHomP p f : loc A ⟶ loc ((baseChange φ).obj A)) ≫ e.hom))).val
  rw [P.map_comp]
  refine Eq.trans ?_ (pull_post_iso D _ (P.mapIso e)).symm
  rw [primeLocalPDivisibleGroupFunctor_map_homToHomP]
  rfl

end Langlands.Shimura.PEL.KottwitzPointCount.VirtualDieudonne
