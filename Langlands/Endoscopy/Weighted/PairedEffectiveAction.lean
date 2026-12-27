import Langlands.Endoscopy.Weighted.PairedLocal
import Langlands.Endoscopy.Weighted.RootSplitting
import Langlands.Endoscopy.Weighted.CoefficientTransportProof

/-! # Removing the kernel of paired monodromy -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.ActionQuotient
open Nonstandard CentralProjection RootInduction
open scoped ValuativeRel

universe u v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

variable {Γ : Type v} [Group Γ] {D : BasedDatum} {σ : Γ →* D.datum.Aut}
  {K : Subgroup Γ} [K.Normal] (hk : K ≤ σ.ker) {S : Set D.I}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D}

/-- The induced action after dividing out a subgroup acting trivially. -/
def action {K : Subgroup Γ} [K.Normal] (hk : K ≤ σ.ker) : Γ ⧸ K →* D.datum.Aut :=
  QuotientGroup.lift K σ hk

theorem levi (h : IsLevi D σ S) : IsLevi D (action hk) S :=
  ⟨h.1, fun q => QuotientGroup.induction_on q h.2⟩

theorem frame (he : InvariantFrame σ e) : InvariantFrame (action hk) e :=
  ⟨he.weyl, fun q => QuotientGroup.induction_on q he.galois⟩

theorem flat (e : V ≃ₗ[ℝ] RealCocharacters D) (S : Set D.I) :
    fixedFlat e (action hk) S = fixedFlat e σ S := by
  ext x
  exact ⟨fun h => ⟨h.1, fun g => h.2 (QuotientGroup.mk g)⟩,
    fun h => ⟨h.1, fun q => QuotientGroup.induction_on q h.2⟩⟩

theorem system : originalSystem D (action hk) = originalSystem D σ := by
  have h : (originalSystem D (action hk)).fixed = (originalSystem D σ).fixed := by
    ext z
    exact ⟨fun hz g => hz (QuotientGroup.mk g), fun hz q => QuotientGroup.induction_on q hz⟩
  exact congrArg (fun H => CorootSystem.mk H (originalSystem D σ).eval) h

theorem tower (S : Set D.I) : rootTower (action hk) S = rootTower σ S :=
  congrArg (fun A : CorootSystem D.I (DualTorus D) =>
    A.tower ((parameterTower.{_,_,0}.1 A S).1)) (system hk)

private def cuts (h : IsLevi D σ S) : (trivial h).Cuts Bool where
  roots b := if b then Set.univ else S
  mono := by
    intro x y hxy
    cases x <;> cases y <;> simp
    exact False.elim ((by decide : ¬ true ≤ false) hxy)
  base := rfl
  full := rfl

theorem starts (h : IsLevi D σ S) : (trivial (levi hk h)).starts = (trivial h).starts := by
  rw [← (cuts (levi hk h)).initial_top, ← (cuts h).initial_top]
  simp only [Cuts.initial, Cuts.Z, Cuts.full, RootInduction.trivial]
  rw [system hk]

/-- The reachable nodes and their ordering are unchanged. -/
def row (h : IsLevi D σ S) (i : (trivial (levi hk h)).Row) : (trivial h).Row :=
  ⟨i.val, by rw [← tower hk S, ← starts hk h]; exact i.property⟩

/-- Stabilization commutes with the quotient, term by term. -/
theorem stable (h : IsLevi D σ S) (f : (trivial h).Row → ℂ) :
    (trivial (levi hk h)).tower.stable (fun i => f (row hk h i)) (full (levi hk h)) =
      (trivial h).tower.stable f (full h) := by
  classical
  let J : Node S → ℂ := fun R =>
    if hr : (rootTower σ S).Reachable (trivial h).starts R then f ⟨R, hr⟩ else 0
  have hj (i : (trivial h).Row) : J i.val = f i := dite_eq_left i.property
  have hj' (i : (trivial (levi hk h)).Row) : J i.val = f (row hk h i) := hj (row hk h i)
  have he : (full (levi hk h)).val = (full h).val :=
    Subtype.ext ((full_val _).trans (full_val _).symm)
  rw [← funext hj', ← funext hj, RootInduction.tower, RootInduction.tower,
    StableTower.stable_below, StableTower.stable_below, he, tower hk]

variable {R : Node S}

include hk in
omit [K.Normal] in
theorem induced_kernel (A : InducedDatum σ R) : K ≤ A.η.ker := by
  intro g hg
  apply RootPairing.Equiv.weightHom_injective A.H.datum
  ext x
  apply A.restrict.e.injective
  change A.restrict.e ((A.η g).weightEquiv x) = A.restrict.e x
  rw [A.action, MonoidHom.mem_ker.mp (hk hg)]
  rfl

/-- Keep all the integral lattice coordinates of an induced system. -/
def induced (A : InducedDatum σ R) : InducedDatum (action hk) R where
  H := A.H
  η := action (induced_kernel hk A)
  T := A.T
  restrict :=
    { e := A.restrict.e
      root := A.restrict.root
      forward := A.restrict.forward
      backward := A.restrict.backward
      action := fun q => QuotientGroup.induction_on q A.restrict.action }
  index := A.index
  root := A.root
  pairing := A.pairing
  action q := QuotientGroup.induction_on q A.action
  roots := A.roots
  levi := levi (induced_kernel hk A) A.levi

variable [Finite Γ]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

private theorem kernel_le (π : UnramifiedQuotient F Γ) (K : Subgroup Γ) [K.Normal] :
    π.proj.ker ≤ ((QuotientGroup.mk' K).comp π.proj).ker := by
  intro g hg
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hg, map_one]

/-- The quotient still receives an unramified surjection from the absolute Galois group. -/
def quotient (π : UnramifiedQuotient F Γ) (K : Subgroup Γ) [K.Normal] :
    UnramifiedQuotient F (Γ ⧸ K) where
  proj := (QuotientGroup.mk' K).comp π.proj
  surj := (QuotientGroup.mk'_surjective K).comp π.surj
  open_ker := Subgroup.isOpen_mono (kernel_le π K) π.open_ker
  inertia := π.inertia.trans (kernel_le π K)

variable {A B : BasedDatum} {ψ : Isogeny A B} (ρ : CommonAction ψ Γ)

/-- Kernel of the first character action. -/
abbrev kernel := ((RootPairing.Equiv.weightHom A.datum).comp ρ.first).ker

theorem first : kernel ρ ≤ ρ.first.ker := by
  intro g hg
  apply RootPairing.Equiv.weightHom_injective A.datum
  exact (show RootPairing.Equiv.weightHom A.datum (ρ.first g) = 1 from hg).trans (map_one _).symm

theorem second : kernel ρ ≤ ρ.second.ker := by
  intro g hg
  have he : ρ.first g = ρ.first 1 := (show ρ.first g = 1 from first ρ hg).trans (map_one _).symm
  have ht := (ψ.out12_faithful A B _ _ (ρ.compat 1)).2 _ _ (ρ.compat g) (by rw [he])
  exact ht.2.trans (map_one _)

/-- Both actions descend to the same effective quotient. -/
def effective : CommonAction ψ (Γ ⧸ kernel ρ) where
  first := action (first ρ)
  second := action (second ρ)
  compat q := QuotientGroup.induction_on q ρ.compat

def pair (M : LeviPair ρ) : LeviPair (effective ρ) where
  first := M.first
  second := M.second
  levi₁ := levi (first ρ) M.levi₁
  levi₂ := levi (second ρ) M.levi₂
  roots := M.roots
  coroots := M.coroots

theorem effective_good (M : LeviPair ρ) {p : ℕ} [Fact p.Prime] (hp : ρ.GoodAt p) :
    (effective ρ).GoodAt p ∧ ¬ p ∣ Nat.card (Γ ⧸ kernel ρ) ∧
      ρ.coefficient M = (effective ρ).coefficient (pair ρ M) := by
  have ht := coefficientTransport ρ (effective ρ) M (pair ρ M) (by
    ext x
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨QuotientGroup.mk g, rfl⟩
    · rintro ⟨q, rfl⟩
      induction q using QuotientGroup.induction_on with
      | _ g => exact ⟨g, rfl⟩) rfl rfl
  refine ⟨(ht.2.2.1 p).mp hp, ?_, ht.2.2.2⟩
  rw [kernel, Nat.card_congr (QuotientGroup.quotientKerEquivRange _).toEquiv]
  exact fun hd => hp.2.1 (dvd_mul_of_dvd_right hd _)

end Langlands.Endoscopy.Weighted.ActionQuotient
