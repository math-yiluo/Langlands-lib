import Langlands.GroupScheme.Loop.LatticeBaseChange
import Langlands.GroupScheme.Loop.LatticeFrameProof
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
import Mathlib.LinearAlgebra.TensorProduct.Lift

/-! # Change of coefficients on GL lattices -/

noncomputable section

open scoped TensorProduct

universe u

namespace Langlands.GroupScheme.Loop
namespace Lattice

variable {r : ℕ} {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]

/-- Change Laurent coefficients along a ring homomorphism. -/
def changeLaurent (f : A →+* B) : LaurentSeries A →+* LaurentSeries B where
  toFun x := x.map f
  map_one' := by
    ext n
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_one]
    split_ifs <;> simp
  map_mul' _ _ := HahnSeries.map_mul (f : A →ₙ+* B)
  map_zero' := by ext; simp
  map_add' _ _ := HahnSeries.map_add (f : A →+ B)

lemma changeLaurent_disc (f : A →+* B) (a : PowerSeries A) :
    changeLaurent f (algebraMap (PowerSeries A) (LaurentSeries A) a) =
      algebraMap (PowerSeries B) (LaurentSeries B) (PowerSeries.map f a) := by
  ext n
  change f ((a : LaurentSeries A).coeff n) = ((PowerSeries.map f a : LaurentSeries B).coeff n)
  rw [PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  split
  · exact map_zero _
  · rfl

lemma mapColumns_smul (f : A →+* B) (a : PowerSeries A) (x : Columns r A) :
    mapColumns f (a • x) = PowerSeries.map f a • mapColumns f x := by
  funext i
  change changeLaurent f (a • x i) = PowerSeries.map f a • changeLaurent f (x i)
  rw [Algebra.smul_def, map_mul, changeLaurent_disc, Algebra.smul_def]

lemma mapColumns_pow (f : A →+* B) (n : ℕ) (x : Columns r A) :
    mapColumns f ((PowerSeries.X ^ n : PowerSeries A) • x) =
      (PowerSeries.X ^ n : PowerSeries B) • mapColumns f x := by
  rw [mapColumns_smul, map_pow, PowerSeries.map_X]

lemma mapColumns_includeDisc (f : A →+* B) (x : Fin r → PowerSeries A) :
    mapColumns f (includeDisc r A x) = includeDisc r B (PowerSeries.map f ∘ x) :=
  funext fun i => changeLaurent_disc f (x i)

lemma mapColumns_mem_extend (f : A →+* B) {L : DiscSubmodule r A} {x : Columns r A}
    (hx : x ∈ L) : mapColumns f x ∈ extend f L :=
  Submodule.subset_span ⟨x, hx, rfl⟩

lemma mapColumns_span (f : A →+* B) {s : Set (Columns r A)} {V : DiscSubmodule r B}
    (h : ∀ x ∈ s, mapColumns f x ∈ V) (x) (hx : x ∈ Submodule.span (PowerSeries A) s) :
    mapColumns f x ∈ V := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact h y hy
  | zero =>
    have he : mapColumns f (0 : Columns r A) = 0 := funext fun _ => map_zero (changeLaurent f)
    rw [he]; exact V.zero_mem
  | add x y _ _ hx hy =>
    have he : mapColumns f (x + y) = mapColumns f x + mapColumns f y :=
      funext fun i => map_add (changeLaurent f) (x i) (y i)
    rw [he]; exact V.add_mem hx hy
  | smul a y _ hy => rw [mapColumns_smul]; exact V.smul_mem _ hy

lemma extend_id (L : DiscSubmodule r A) : extend (RingHom.id A) L = L := by
  have h : mapColumns (r := r) (RingHom.id A) = id := by
    funext x i
    ext
    rfl
  rw [extend, h, Set.image_id, Submodule.span_eq]

lemma extend_comp (f : A →+* B) (g : B →+* C) (L : DiscSubmodule r A) :
    extend g (extend f L) = extend (g.comp f) L := by
  have he (x : Columns r A) : mapColumns g (mapColumns f x) = mapColumns (g.comp f) x := by
    funext i
    ext
    rfl
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · rintro _ ⟨x, hx, rfl⟩
    refine mapColumns_span g ?_ x hx
    rintro _ ⟨y, hy, rfl⟩
    rw [he]; exact mapColumns_mem_extend _ hy
  · rintro _ ⟨x, hx, rfl⟩
    rw [← he]; exact mapColumns_mem_extend g (mapColumns_mem_extend f hx)

lemma HasBounds.extend {N : ℕ} {L : DiscSubmodule r A} (h : HasBounds N L) (f : A →+* B) :
    HasBounds N (Lattice.extend f L) := by
  constructor
  · rintro _ ⟨x, rfl⟩
    have he (i : Fin r) : (PowerSeries.X ^ N : PowerSeries B) •
        includeDisc r B (Pi.single i 1) ∈ Lattice.extend f L := by
      have hi := mapColumns_mem_extend f (h.1 _ ⟨Pi.single i 1, rfl⟩)
      rw [mapColumns_pow, mapColumns_includeDisc] at hi
      have ha : PowerSeries.map f ∘ Pi.single i 1 = (Pi.single i 1 : Fin r → PowerSeries B) := by
        ext j : 1
        by_cases hj : j = i <;> simp [hj]
      rwa [ha] at hi
    have hsum : x = ∑ i, x i • (Pi.single i (1 : PowerSeries B) : Fin r → PowerSeries B) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hsum, map_sum, Finset.smul_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul, smul_comm]
    exact Submodule.smul_mem _ (x i) (he i)
  · intro x hx
    change x ∈ Submodule.span _ _ at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨z, hz, rfl⟩ := hy
      rw [← mapColumns_pow]
      obtain ⟨a, ha⟩ := h.2 z hz
      exact ⟨_, (mapColumns_includeDisc f a).symm.trans (congrArg (mapColumns f) ha)⟩
    | zero => simp
    | add _ _ _ _ hx hy => rw [smul_add]; exact Submodule.add_mem _ hx hy
    | smul a y _ hy => rw [smul_comm]; exact Submodule.smul_mem _ a hy

lemma HasBounds.full {N : ℕ} {L : DiscSubmodule r A} (h : HasBounds N L) :
    Submodule.span (LaurentSeries A) (L : Set (Columns r A)) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨m, hm⟩ := exists_pow_smul_mem_standard x
  have hx := h.1 _ hm
  rw [← mul_smul, ← pow_add] at hx
  rw [IsLocalization.mem_span_iff (Submonoid.powers (PowerSeries.X : PowerSeries A)),
    Submodule.span_eq]
  let s : Submonoid.powers (PowerSeries.X : PowerSeries A) := ⟨_, N + m, rfl⟩
  refine ⟨_, hx, s, ?_⟩
  change x = IsLocalization.mk' (LaurentSeries A) 1 s • s.val • x
  rw [smul_comm, ← smul_assoc, IsLocalization.smul_mk'_self, map_one, one_smul]

/-- A flat module embeds after an intermediate base change when the scalar map
from the intermediate to the final ring is injective. -/
private lemma lift_injective {R S T M V : Type u} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    [AddCommGroup M] [Module R M] [Module.Flat R M]
    [AddCommGroup V] [Module R V] [Module S V] [Module T V]
    [IsScalarTower R S V] [IsScalarTower S T V] [IsScalarTower R T V]
    {g : M →ₗ[R] V} (hg : IsBaseChange T g) (hi : Function.Injective (algebraMap S T)) :
    Function.Injective (g.liftBaseChange S) := by
  let i := (Algebra.linearMap S T).restrictScalars R
  have hinj := Module.Flat.rTensor_preserves_injective_linearMap (M := M) i hi
  have he (z : S ⊗[R] M) : g.liftBaseChange S z = hg.equiv (i.rTensor M z) := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | tmul s m =>
      rw [LinearMap.liftBaseChange_tmul, LinearMap.rTensor_tmul, hg.equiv_tmul]
      exact (IsScalarTower.algebraMap_smul T _ _).symm
  intro x y h
  rw [he, he] at h
  exact hinj (hg.equiv.injective h)

lemma tensor_extend (L : Lattice r A) (f : A →+* B) :
    letI : Algebra (PowerSeries A) (PowerSeries B) := (PowerSeries.map f).toAlgebra
    ∃ e : PowerSeries B ⊗[PowerSeries A] L.val ≃ₗ[PowerSeries B] extend f L.val,
      ∀ x : L.val, (e (1 ⊗ₜ[PowerSeries A] x)).val = mapColumns f x.val := by
  let : Algebra (PowerSeries A) (PowerSeries B) := (PowerSeries.map f).toAlgebra
  let : Algebra (LaurentSeries A) (LaurentSeries B) := (changeLaurent f).toAlgebra
  let : Algebra (PowerSeries A) (LaurentSeries B) :=
    ((changeLaurent f).comp (algebraMap (PowerSeries A) (LaurentSeries A))).toAlgebra
  have : IsScalarTower (PowerSeries A) (LaurentSeries A) (LaurentSeries B) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower (PowerSeries A) (PowerSeries B) (LaurentSeries B) :=
    IsScalarTower.of_algebraMap_eq (changeLaurent_disc f)
  have := L.property.projective
  let j : Columns r A →ₗ[LaurentSeries A] Columns r B := LinearMap.pi fun i =>
    (Algebra.linearMap (LaurentSeries A) (LaurentSeries B)).comp (LinearMap.proj i)
  have hj : IsBaseChange (LaurentSeries B) j :=
    IsBaseChange.pi (fun _ => Algebra.linearMap _ _) fun _ => IsBaseChange.linearMap _ _
  let g := (j.restrictScalars (PowerSeries A)).comp L.val.subtype
  have hg : IsBaseChange (LaurentSeries B) g := (isBaseChange L).comp hj
  have hi : Function.Injective (algebraMap (PowerSeries B) (LaurentSeries B)) :=
    HahnSeries.ofPowerSeries_injective
  have hr : LinearMap.range (g.liftBaseChange (PowerSeries B)) = extend f L.val := by
    rw [LinearMap.range_liftBaseChange, extend]
    congr 1
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y.val, y.property, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, rfl⟩
  refine ⟨(LinearEquiv.ofInjective _ (lift_injective hg hi)).trans
    (LinearEquiv.ofEq _ _ hr), fun x => ?_⟩
  change g.liftBaseChange (PowerSeries B) (1 ⊗ₜ[PowerSeries A] x) = g x
  rw [LinearMap.liftBaseChange_tmul, one_smul]

end Lattice

/-- Coefficient change preserves GL lattices and realizes disc base change. -/
theorem latticeBaseChange : LatticeBaseChangeStatement.{u} := by
  intro r A _ L
  refine ⟨Lattice.extend_id _, ?_⟩
  intro B _ f
  have ht := Lattice.tensor_extend L f
  refine ⟨?_, fun h => Lattice.HasBounds.extend h f, fun g => Lattice.extend_comp f g _, ht⟩
  let : Algebra (PowerSeries A) (PowerSeries B) := (PowerSeries.map f).toAlgebra
  have := L.property.finite
  have := L.property.projective
  obtain ⟨e, _⟩ := ht
  obtain ⟨N, hN⟩ := (latticeBounds L).1
  exact ⟨Module.Finite.equiv e, Module.Projective.of_equiv' e,
    (Lattice.HasBounds.extend hN f).full⟩

end Langlands.GroupScheme.Loop
