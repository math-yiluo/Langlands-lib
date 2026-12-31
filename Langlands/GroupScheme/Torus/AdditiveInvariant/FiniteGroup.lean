import Langlands.GroupScheme.Torus.AdditiveInvariant.Commutative
import Langlands.Representation.Finite.ModularArtinInduction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.GroupTheory.Perm.Cycle.Type

noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits
open scoped MonoidAlgebra
namespace Langlands.TorusInvariant

variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V]
variable {k : Type} [CommRing k]

/-- The integral action underlying a representation. -/
def underlying (X : Rep.{u} k G) : Representation ℤ G X where
  toFun g := (X.ρ g).toAddMonoidHom.toIntLinearMap
  map_one' := by ext x; change X.ρ 1 x = x; rw [map_one]; rfl
  map_mul' g h := by ext x; change X.ρ (g*h) x = X.ρ g (X.ρ h x); rw [map_mul]; rfl

abbrev view (w : Value ℤ[G] V) (X : Rep.{u} k G) := w (underlying X).asModule

variable {w : Value ℤ[G] V}

/-- Equivariance over the integers suffices for linearity over the group ring. -/
def integralMap {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    (ρ : Representation ℤ G A) (σ : Representation ℤ G B)
    (f : A →+ B) (hf : ∀ g a, f (ρ g a) = σ g (f a)) : ρ.asModule →ₗ[ℤ[G]] σ.asModule :=
  Representation.IntertwiningMap.equivLinearMapAsModule ρ σ
    ⟨f.toIntLinearMap, fun g => LinearMap.ext (hf g)⟩

def underlyingMap {X Y : Rep.{u} k G} (f : X ⟶ Y) :
    (underlying X).asModule →ₗ[ℤ[G]] (underlying Y).asModule :=
  integralMap _ _ f.hom.toLinearMap.toAddMonoidHom f.hom.isIntertwining

lemma Additive.view_iso (h : Additive w) {X Y : Rep.{u} k G} (e : X ≅ Y)
    [Module.Finite ℤ Y.V] : view w X = view w Y := by
  have : Module.Finite ℤ (underlying Y).asModule :=
    Module.Finite.equiv (underlying Y).asModuleEquiv.symm
  exact h.congr (LinearEquiv.ofBijective (underlyingMap e.hom)
    ⟨(Rep.mono_iff_injective _).1 (inferInstance : Mono e.hom),
     (Rep.epi_iff_surjective _).1 (inferInstance : Epi e.hom)⟩)

lemma Additive.view_exact (h : Additive w) {S : ShortComplex (Rep.{u} k G)} (hs : S.ShortExact)
    [Module.Finite ℤ S.X₂.V] : view w S.X₂ = view w S.X₁ + view w S.X₃ := by
  have : Module.Finite ℤ (underlying S.X₂).asModule :=
    Module.Finite.equiv (underlying S.X₂).asModuleEquiv.symm
  exact h (underlyingMap S.f) (underlyingMap S.g)
    ((Rep.mono_iff_injective _).1 hs.mono_f)
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      (hs.exact.map (forget₂ (Rep.{u} k G) (ModuleCat.{u} k))))
    ((Rep.epi_iff_surjective _).1 hs.epi_g)

abbrev asRep (G : Type u) [Group G] (M : Type u) [AddCommGroup M] [Module ℤ[G] M] :=
  Rep.of (Representation.ofModule' (k := ℤ) (G := G) M)

def asRepMap {A B : Type u} [AddCommGroup A] [AddCommGroup B] [Module ℤ[G] A] [Module ℤ[G] B]
    (f : A →ₗ[ℤ[G]] B) : asRep G A ⟶ asRep G B :=
  Rep.ofHom ⟨f.toAddMonoidHom.toIntLinearMap, fun g =>
    LinearMap.ext fun x => f.map_smul (MonoidAlgebra.of ℤ G g) x⟩

def coindValue (w : Value ℤ[G] V) (H : Subgroup G) : Value ℤ[H] V :=
  fun M _ _ => view w (Rep.coind H.subtype (asRep H M))

variable [Finite G]

lemma Additive.coind (h : Additive w) (H : Subgroup G) : Additive (coindValue w H) := by
  classical
  intro A B C _ _ _ _ _ _ _ i p hi hex hp
  have hz : asRepMap i ≫ asRepMap p = 0 := by
    ext x
    exact hex.apply_apply_eq_zero x
  let S := ShortComplex.mk (asRepMap i) (asRepMap p) hz
  have hs : S.ShortExact := {
    exact := by
      rw [← ShortComplex.exact_map_iff_of_faithful _ (forget₂ (Rep.{u} ℤ H) (ModuleCat ℤ))]
      exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 hex
    mono_f := (Rep.mono_iff_injective _).2 hi
    epi_g := (Rep.epi_iff_surjective _).2 hp }
  let F := Rep.coindFunctor.{u} ℤ H.subtype
  have : Mono S.f := hs.mono_f
  have : Epi S.g := hs.epi_g
  let := Fintype.ofFinite G
  have hfin : Module.Finite ℤ (S.map F).X₂.V :=
    inferInstanceAs (Module.Finite ℤ (Representation.coindV H.subtype (asRep H B).ρ))
  exact @Additive.view_exact _ _ _ _ _ _ w h _ (hs.map F) hfin

/-- Forgetting the coefficient ring commutes with coinduction. -/
def coindEquiv (H : Subgroup G) (N : Rep.{u} k H) :
    (underlying (Rep.coind H.subtype N)).asModule ≃ₗ[ℤ[G]]
    (underlying (Rep.coind H.subtype (asRep H (underlying N).asModule))).asModule := by
  let e := (underlying N).asModuleEquiv
  let a : Rep.coind H.subtype N ≃+ Rep.coind H.subtype (asRep H (underlying N).asModule) := {
    toFun := fun f => ⟨fun g => e.symm (f.val g), fun x y => by
      dsimp only
      rw [f.property x y]
      exact (underlying N).asModuleEquiv_symm_map_rho x _⟩
    invFun := fun f => ⟨fun g => e (f.val g), fun x y => by
      dsimp only
      rw [f.property x y]
      apply e.symm.injective
      rw [LinearEquiv.symm_apply_apply]
      exact ((underlying N).asModuleEquiv_symm_map_rho x _).symm⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl }
  exact LinearEquiv.ofBijective (integralMap _ _ a.toAddMonoidHom (fun _ _ => rfl)) a.bijective

variable [Module ℚ V]

lemma Additive.cyclic (h : Additive w) (H : Subgroup G) [IsCyclic H]
    (N : Rep.{u} k H) [Finite N.V] : view w (Rep.ind H.subtype N) = 0 := by
  classical
  let := IsCyclic.commGroup (α := H)
  have : Module.Finite ℤ ℤ[H] := Module.Finite.of_basis (MonoidAlgebra.basis H ℤ)
  have : Module.Free ℤ ℤ[H] := Module.Free.of_basis (MonoidAlgebra.basis H ℤ)
  have hn : Finite (underlying N).asModule :=
    Finite.of_injective _ (underlying N).asModuleEquiv.injective
  have hc : Finite (Rep.coind H.subtype N).V :=
    inferInstanceAs (Finite (Representation.coindV H.subtype N.ρ))
  have hcf : Module.Finite ℤ (Rep.coind H.subtype N).V := Module.Finite.of_finite
  have : Module.Finite ℤ (underlying (Rep.coind H.subtype N)).asModule :=
    Module.Finite.equiv (underlying (Rep.coind H.subtype N)).asModuleEquiv.symm
  exact (h.view_iso (Rep.indCoindIso N)).trans ((h.congr (coindEquiv H N).symm).symm.trans
    (Additive.commutative (R := ℤ[H]) (w := coindValue w H) (h.coind H)
      (underlying N).asModule))

lemma Additive.modular (h : Additive w) (p : ℕ) [Fact p.Prime]
    (X : Rep.{u} (ZMod p) G) [Finite X.V] : view w X = 0 := by
  refine (Module.forall_dual_apply_eq_zero_iff ℚ _).mp fun φ => ?_
  let f : Rep.{u} (ZMod p) G → ℝ := fun Y => φ (view w Y)
  have hf : f X = 0 := by
    refine Langlands.FiniteRep.modularArtinInduction (ZMod p) G f ?_ ?_ X
      Module.Finite.of_finite
    · intro S hs hS
      have : Finite S.X₂.V := Module.finite_of_finite (ZMod p)
      have : Module.Finite ℤ S.X₂.V := Module.Finite.of_finite
      simp only [f, h.view_exact hs, map_add, Rat.cast_add]
    · intro H hH _ N hN
      have : Finite N.V := Module.finite_of_finite (ZMod p)
      change (φ (view w (Rep.ind H.subtype N)) : ℝ) = 0
      rw [h.cyclic H N, map_zero, Rat.cast_zero]
  exact Rat.cast_eq_zero.mp hf

/-- Recover the original group-ring module from its action. -/
def moduleEquiv (G : Type u) [Group G] (M : Type u) [AddCommGroup M] [Module ℤ[G] M] :
    (Representation.ofModule' (k := ℤ) (G := G) M).asModule ≃ₗ[ℤ[G]] M := by
  let ρ := Representation.ofModule' (k := ℤ) (G := G) M
  refine { ρ.asModuleEquiv.toAddEquiv with map_smul' := ?_ }
  intro r x
  change ρ.asModuleEquiv (r • x) = r • ρ.asModuleEquiv x
  rw [ρ.asModuleEquiv_map_smul]
  have he : ρ.asAlgebraHom = Algebra.lsmul ℤ ℤ M :=
    (MonoidAlgebra.lift ℤ (M →ₗ[ℤ] M) G).apply_symm_apply _
  rw [he]
  rfl

def zmodRep (p : ℕ) {M : Type u} [AddCommGroup M] [Module (ZMod p) M]
    (ρ : Representation ℤ G M) : Representation (ZMod p) G M where
  toFun g := (ρ g).toAddMonoidHom.toZModLinearMap p
  map_one' := by ext y; rw [map_one]; rfl
  map_mul' g k := by ext y; rw [map_mul]; rfl

lemma Additive.simple (h : Additive w) (M : Type u) [AddCommGroup M] [Module ℤ[G] M]
    [Finite M] [IsSimpleModule ℤ[G] M] : w M = 0 := by
  have : Nontrivial M := IsSimpleModule.nontrivial ℤ[G] M
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (Finite.one_lt_card_iff_nontrivial.mpr
    (inferInstance : Nontrivial M)).ne'
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,hx⟩ := exists_prime_addOrderOf_dvd_card' p hd
  obtain ⟨hx,hx'⟩ := addOrderOf_eq_prime_iff.mp hx
  let : Module (ZMod p) M := AddCommGroup.zmodModule (n := p) fun y => by
    obtain ⟨r,rfl⟩ := IsSimpleModule.toSpanSingleton_surjective ℤ[G] hx' y
    change p • (r • x) = 0
    rw [← smul_comm r, hx, smul_zero]
  let ρ := Representation.ofModule' (k := ℤ) (G := G) M
  let σ := zmodRep p ρ
  have he : underlying (Rep.of σ) = ρ := by ext; rfl
  have hσ : view w (Rep.of σ) = 0 := h.modular p (Rep.of σ)
  change w (underlying (Rep.of σ)).asModule = 0 at hσ
  have : Module.Finite ℤ M := Module.Finite.of_finite
  rw [he, h.congr (moduleEquiv G M)] at hσ
  exact hσ

/-- An additive invariant on integral representations of a finite group with
values in a rational vector space vanishes on finite representations. -/
lemma Additive.finiteGroup (h : Additive w) (M : Type u) [AddCommGroup M] [Module ℤ[G] M]
    [Finite M] : w M = 0 := by
  cases subsingleton_or_nontrivial M with
  | inl hs => exact h.zero M
  | inr ht =>
    have : Module.Finite ℤ M := Module.Finite.of_finite
    obtain ⟨P,hP,hs⟩ := finite_step (S := ℤ[G]) M
    have : Finite (M ⧸ P) := Finite.of_surjective _ P.mkQ_surjective
    rw [h.quot P, h.simple (M ⧸ P), h.finiteGroup P, add_zero]
termination_by Nat.card M

end Langlands.TorusInvariant
