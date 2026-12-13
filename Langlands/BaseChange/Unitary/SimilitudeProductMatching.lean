import Langlands.Representation.Hecke.BiInvariantPiProduct
import Langlands.BaseChange.Unitary.SimilitudeChartProductSatake
import Langlands.BaseChange.Unitary.SimilitudeChartTorus
import Langlands.BaseChange.Unitary.SimilitudeLeviSatakeLinearity
import Langlands.BaseChange.Unitary.SimilitudeRegularFundamentalLemma

/-! # Passing Satake matching through products of linear functionals -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

open Langlands.HarmonicAnalysis Langlands.Hecke.TestFunction

namespace Langlands.BaseChange.Unitary

section Expansion

variable {I : Type*} [Fintype I] [Nonempty I] {G : I → Type*} [∀ i, Group (G i)]
  [∀ i, TopologicalSpace (G i)] [∀ i, T2Space (G i)] (K : ∀ i, Subgroup (G i))

/-- Spherical functions on a product admit finite expansions by spherical tensors. -/
theorem sphericalTensorExpansion (f : SchwartzBruhat (∀ i, G i))
    (hf : f ∈ biInvariant (Subgroup.pi Set.univ K) (Subgroup.pi Set.univ K)) :
    ∃ (m : ℕ) (a : Fin m → ∀ i, biInvariant (K i) (K i)),
      f = ∑ j, SchwartzBruhat.piTensor (fun i => (a j i).val) := by
  let e := (Fintype.equivFin I).symm
  let h := Homeomorph.piCongrLeft (Y := G) e
  let L := Subgroup.pi Set.univ (fun j => K (e j))
  have he (x) (i) : h x (e i) = x i := Equiv.piCongrLeft_apply_apply _ _ _ _
  have hm (x y) : h (x * y) = h x * h y := by
    funext i
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [Pi.mul_apply, he, he, he]
    rfl
  have hk (x : L) : h x.val ∈ Subgroup.pi Set.univ K := by
    intro i _
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [he]
    exact x.property j trivial
  have hg : pullback h f ∈ biInvariant L L := by
    constructor
    · intro k x
      change f (h (k.val * x)) = f (h x)
      rw [hm]
      exact hf.1 ⟨_,hk k⟩ _
    · intro k x
      change f (h (x * k.val)) = f (h x)
      rw [hm]
      exact hf.2 ⟨_,hk k⟩ _
  obtain ⟨m,a,ha⟩ := biInvariantPiTensorExpansion (G := fun j => G (e j))
    Fintype.card_pos _ hg
  refine ⟨m, fun j => Equiv.piCongrLeft (fun i => biInvariant (K i) (K i)) e (a j), ?_⟩
  ext x
  obtain ⟨y,rfl⟩ := h.surjective x
  let ev : SchwartzBruhat (∀ i, G i) →ₗ[ℂ] ℂ :=
    ⟨⟨fun g => g (h y), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  change _ = ev _
  rw [map_sum]
  refine (ha y).trans (Finset.sum_congr rfl fun j _ => ?_)
  simp only [ev, LinearMap.coe_mk, AddHom.coe_mk, SchwartzBruhat.piTensor_apply]
  exact Fintype.prod_equiv e _ _ fun i => by rw [he, Equiv.piCongrLeft_apply_apply]

end Expansion

section Separation

variable {I : Type*} [Fintype I] {A B Z : I → Type*}
  [∀ i, AddCommMonoid (A i)] [∀ i, Module ℂ (A i)]
  [∀ i, AddCommMonoid (B i)] [∀ i, Module ℂ (B i)]

/-- Replace character evaluations by the matching linear forms one factor at a time.
The two sums can have unrelated numbers of terms. -/
theorem matching_prod_of_linear (s : ∀ i, Z i → A i →ₗ[ℂ] ℂ)
    (t : ∀ i, Z i → B i →ₗ[ℂ] ℂ) (u : ∀ i, A i →ₗ[ℂ] ℂ) (v : ∀ i, B i →ₗ[ℂ] ℂ)
    (h : ∀ i a b, (∀ z, s i z a = t i z b) → u i a = v i b)
    [∀ i, Nonempty (Z i)] {m k : ℕ} (a : Fin m → ∀ i, A i) (b : Fin k → ∀ i, B i)
    (hs : ∀ z : ∀ i, Z i, (∑ j, ∏ i, s i (z i) (a j i)) = ∑ j, ∏ i, t i (z i) (b j i)) :
    (∑ j, ∏ i, u i (a j i)) = ∑ j, ∏ i, v i (b j i) := by
  classical
  have step (S : Finset I) (z : ∀ i, Z i) :
      (∑ j, ∏ i, if i ∈ S then u i (a j i) else s i (z i) (a j i)) =
        ∑ j, ∏ i, if i ∈ S then v i (b j i) else t i (z i) (b j i) := by
    induction S using Finset.induction_on generalizing z with
    | empty => simpa using hs z
    | @insert i S hi ih =>
      let c (j : Fin m) := ∏ l ∈ Finset.univ.erase i,
        if l ∈ S then u l (a j l) else s l (z l) (a j l)
      let d (j : Fin k) := ∏ l ∈ Finset.univ.erase i,
        if l ∈ S then v l (b j l) else t l (z l) (b j l)
      have rest {f g : I → ℂ} (e : ∀ l, l ≠ i → f l = g l) :
          (∏ l, f l) = (∏ l ∈ Finset.univ.erase i, g l) * f i := by
        rw [← Finset.prod_erase_mul _ f (Finset.mem_univ i)]
        exact congrArg (· * f i) (Finset.prod_congr rfl fun l hl => e l (Finset.mem_erase.mp hl).1)
      have H := h i (∑ j, c j • a j i) (∑ j, d j • b j i) (by
        intro w
        simp only [map_sum, map_smul, smul_eq_mul]
        refine Eq.trans ?_ ((ih (Function.update z i w)).trans ?_)
        · refine Finset.sum_congr rfl fun j _ => Eq.symm ?_
          unfold c
          refine (rest (g := fun l => if l ∈ S then u l (a j l) else s l (z l) (a j l))
            (fun l hl => by simp [hl])).trans ?_
          simp [hi]
        · refine Finset.sum_congr rfl fun j _ => ?_
          unfold d
          refine (rest (g := fun l => if l ∈ S then v l (b j l) else t l (z l) (b j l))
            (fun l hl => by simp [hl])).trans ?_
          simp [hi])
      simp only [map_sum, map_smul, smul_eq_mul] at H
      refine Eq.trans ?_ (H.trans ?_)
      · refine Finset.sum_congr rfl fun j _ => ?_
        refine (rest (g := fun l => if l ∈ S then u l (a j l) else s l (z l) (a j l))
          (fun l hl => by simp [hl])).trans ?_
        simp [c]
      · refine Finset.sum_congr rfl fun j _ => Eq.symm ?_
        refine (rest (g := fun l => if l ∈ S then v l (b j l) else t l (z l) (b j l))
          (fun l hl => by simp [hl])).trans ?_
        simp [d]
  simpa using step Finset.univ (fun i => Classical.arbitrary (Z i))

end Separation

namespace UnramifiedSimilitudeDatum

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] (D : UnramifiedSimilitudeDatum F n)

/-- The upper Satake evaluation at a character pulled back along the torus norm. -/
def normSatakeLinear (χ : D.base.UnramifiedCharacter) :
    ↥(biInvariant D.upper.K.subgroup D.upper.K.subgroup) →ₗ[ℂ] ℂ :=
  D.upper.satakeLinear ⟨χ.val.comp D.torusNorm, fun _ ht => χ.property _ (D.torusNorm_mem_K ht)⟩

end UnramifiedSimilitudeDatum

/-- The relative spherical fundamental lemmas give matching products of any
linear forms whose equality is implied by regular stable matching. -/
theorem matching_prod_of_core {I : Type*} [Fintype I] {F : I → Type*}
    [∀ i, Field (F i)] [∀ i, CharZero (F i)] [∀ i, TopologicalSpace (F i)]
    [∀ i, ValuativeRel (F i)] [∀ i, IsNonarchimedeanLocalField (F i)] {n : ℕ} [NeZero n]
    (D : ∀ i, UnramifiedSimilitudeDatum (F i) n)
    (core : ∀ i f φ, IsNormPair (D i) f φ → RegularStableMatching (D i) f φ)
    (u : ∀ i, ↥(biInvariant (D i).base.K.subgroup (D i).base.K.subgroup) →ₗ[ℂ] ℂ)
    (v : ∀ i, ↥(biInvariant (D i).upper.K.subgroup (D i).upper.K.subgroup) →ₗ[ℂ] ℂ)
    (h : ∀ i (f : biInvariant (D i).base.K.subgroup (D i).base.K.subgroup)
      (φ : biInvariant (D i).upper.K.subgroup (D i).upper.K.subgroup),
      RegularStableMatching (D i) f.val φ.val → u i f = v i φ)
    {m k : ℕ} (a : Fin m → ∀ i, biInvariant (D i).base.K.subgroup (D i).base.K.subgroup)
    (b : Fin k → ∀ i, biInvariant (D i).upper.K.subgroup (D i).upper.K.subgroup)
    (hs : ∀ χ : ∀ i, (D i).base.UnramifiedCharacter,
      (∑ j, ∏ i, (D i).base.satakeTransform (a j i).val (χ i).val) =
        ∑ j, ∏ i, (D i).upper.satakeTransform (b j i).val ((χ i).val.comp (D i).torusNorm)) :
    (∑ j, ∏ i, u i (a j i)) = ∑ j, ∏ i, v i (b j i) := by
  have (i : I) : Nonempty (D i).base.UnramifiedCharacter := ⟨⟨1, fun _ _ => rfl⟩⟩
  exact matching_prod_of_linear (fun i => (D i).base.satakeLinear)
    (fun i => (D i).normSatakeLinear) u v
    (fun i f φ he => h i f φ (core i _ _ ⟨f.property, φ.property, he⟩)) a b hs

end Langlands.BaseChange.Unitary
