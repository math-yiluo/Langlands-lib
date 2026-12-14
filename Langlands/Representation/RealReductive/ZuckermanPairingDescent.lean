import Langlands.Representation.RealReductive.ZuckermanPairingStokes

/-! # Exterior pairings on relative cohomology -/

noncomputable section
set_option autoImplicit false

namespace Langlands.RealReductive.Zuckerman

open Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

variable {L V : Type*} [LieRing L] [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V]
  {π : L →ₗ⁅ℂ⁆ Module.End ℂ V} {s : LieSubalgebra ℂ L} {q r : ℕ}

namespace CochainFamily

local notation "C" => CochainFamily L V

/-- Inclusion of the cochains of a single degree. -/
def homogeneous (q : ℕ) : (L [⋀^Fin q]→ₗ[ℂ] V) →ₗ[ℂ] C :=
  LinearMap.single ℂ (fun n => L [⋀^Fin n]→ₗ[ℂ] V) q

@[simp] theorem homogeneous_same (f : L [⋀^Fin q]→ₗ[ℂ] V) : homogeneous q f q = f :=
  by simp [homogeneous]

theorem homogeneous_ne (f : L [⋀^Fin q]→ₗ[ℂ] V) (hne : r ≠ q) : homogeneous q f r = 0 :=
  by simp [homogeneous, hne]

theorem parity_homogeneous (f : L [⋀^Fin q]→ₗ[ℂ] V) :
    parity (homogeneous q f) = (-1 : ℂ)^q • homogeneous q f := by
  funext n
  change (-1 : ℂ)^n • homogeneous q f n = (-1 : ℂ)^q • homogeneous q f n
  by_cases hn : n = q
  · subst n; rfl
  · rw [homogeneous_ne f hn, smul_zero, smul_zero]

theorem diff_homogeneous (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (f : L [⋀^Fin q]→ₗ[ℂ] V) :
    diff π (homogeneous q f) = homogeneous (q+1) (chevalleyEilenbergD π q f) := by
  funext n
  cases n with
  | zero => rw [homogeneous_ne _ (Nat.succ_ne_zero q).symm]; rfl
  | succ n =>
    change chevalleyEilenbergD π n (homogeneous q f n) = _
    by_cases hn : n = q
    · subst n; rw [homogeneous_same, homogeneous_same]
    · rw [homogeneous_ne _ hn, map_zero, homogeneous_ne _ (Nat.succ_ne_succ_iff.mpr hn)]

theorem ins_homogeneous_zero (f : L [⋀^Fin 0]→ₗ[ℂ] V) (X : L) :
    ins X (homogeneous 0 f) = 0 := by
  funext n
  change (homogeneous 0 f (n+1)).curryLeft X = 0
  rw [homogeneous_ne f (Nat.succ_ne_zero _), AlternatingMap.curryLeft_zero]
  rfl

theorem ins_homogeneous_succ (f : L [⋀^Fin (q+1)]→ₗ[ℂ] V) (X : L) :
    ins X (homogeneous (q+1) f) = homogeneous q (f.curryLeft X) := by
  funext n
  change (homogeneous (q+1) f (n+1)).curryLeft X = _
  by_cases hn : n = q
  · subst n; rw [homogeneous_same, homogeneous_same]
  · rw [homogeneous_ne _ hn, homogeneous_ne _ (Nat.succ_ne_succ_iff.mpr hn),
      AlternatingMap.curryLeft_zero]
    rfl

theorem ins_relative {f : L [⋀^Fin q]→ₗ[ℂ] V} (hf : f ∈ relativeCochains π s q) :
    ∀ X ∈ s, ins X (homogeneous q f) = 0 := by
  intro X hX
  cases q with
  | zero => exact ins_homogeneous_zero _ _
  | succ q =>
    rw [ins_homogeneous_succ]
    have he : f.curryLeft X = 0 := AlternatingMap.ext fun x =>
      hf.1 (Fin.cons X x) 0 (by simpa using hX)
    rw [he, map_zero]

theorem diff_cocycle (z : relativeCocycles π s q) : diff π (homogeneous q z.val) = 0 := by
  have h : chevalleyEilenbergD π q z.val = 0 := by
    apply AlternatingMap.ext
    intro x
    rw [chevalleyEilenbergD_apply, LinearMap.mem_ker.mp z.property.2]
    rfl
  rw [diff_homogeneous, h, map_zero]

theorem diff_coboundary {z : relativeCocycles π s (q+1)} (hz : z ∈ relativeCoboundaries π s (q+1)) :
    ∃ f ∈ relativeCochains π s q, diff π (homogeneous q f) = homogeneous (q+1) z.val := by
  obtain ⟨f, hf, he⟩ := hz
  have h : chevalleyEilenbergD π q f = z.val := by
    apply AlternatingMap.ext
    intro x
    rw [chevalleyEilenbergD_apply, he]
  exact ⟨f, hf, by rw [diff_homogeneous, h]⟩

end CochainFamily

open CochainFamily

/-- Data for a sesquilinear pairing on relative cohomology. -/
structure ExteriorPairing (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (s : LieSubalgebra ℂ L) where
  σ : L →ₗ⋆[ℂ] L
  bracket : ∀ X Y, σ ⁅X,Y⁆ = ⁅σ X, σ Y⁆
  stable : ∀ X ∈ s, σ X ∈ s
  B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ
  skew : ∀ X x y, B (π X x) y = -B x (π (σ X) y)
  args : List L
  good : IsBracketList s args

namespace ExteriorPairing

variable (P : ExteriorPairing π s)

theorem left_zero (z : relativeCocycles π s q) (w : relativeCocycles π s r)
    (hz : z ∈ relativeCoboundaries π s q) :
    exteriorPair P.σ P.B P.args (homogeneous q z.val) (homogeneous r w.val) = 0 := by
  cases q with
  | zero =>
    have he : z = 0 := hz
    simp [he]
  | succ q =>
    obtain ⟨f, hf, hd⟩ := diff_coboundary hz
    have h := exteriorPair_stokes π P.σ (ins_relative hf)
      (fun X hX => ins_relative w.property.1 _ (P.stable X hX)) P.bracket P.B P.skew P.good
    rwa [hd, diff_cocycle, map_zero, add_zero] at h

theorem right_zero (z : relativeCocycles π s q) (w : relativeCocycles π s r)
    (hw : w ∈ relativeCoboundaries π s r) :
    exteriorPair P.σ P.B P.args (homogeneous q z.val) (homogeneous r w.val) = 0 := by
  cases r with
  | zero =>
    have he : w = 0 := hw
    simp [he]
  | succ r =>
    obtain ⟨f, hf, hd⟩ := diff_coboundary hw
    have h := exteriorPair_stokes π P.σ (ins_relative z.property.1)
      (fun X hX => ins_relative hf _ (P.stable X hX)) P.bracket P.B P.skew P.good
    rw [hd, diff_cocycle, map_zero, LinearMap.zero_apply, zero_add, parity_homogeneous,
      map_smul, LinearMap.smul_apply, smul_eq_zero] at h
    exact h.resolve_left (pow_ne_zero _ (by norm_num))

variable (q r)

/-- Pair a cocycle with a class by passing to the quotient in the second variable. -/
def pairRight : relativeCocycles π s q →ₗ[ℂ] relativeLieAlgebraCohomology π s r →ₗ⋆[ℂ] ℂ where
  toFun z := (relativeCoboundaries π s r).liftQ
    ((exteriorPair P.σ P.B P.args (homogeneous q z.val)).comp
      ((homogeneous r).comp (relativeCocycles π s r).subtype)) (fun w => P.right_zero z w)
  map_add' z w := by
    apply LinearMap.ext
    intro x
    obtain ⟨f, rfl⟩ := (relativeCoboundaries π s r).mkQ_surjective x
    change exteriorPair P.σ P.B P.args (homogeneous q (z.val + w.val)) (homogeneous r f.val) = _
    rw [map_add, map_add, LinearMap.add_apply]
    rfl
  map_smul' c z := by
    apply LinearMap.ext
    intro x
    obtain ⟨f, rfl⟩ := (relativeCoboundaries π s r).mkQ_surjective x
    change exteriorPair P.σ P.B P.args (homogeneous q (c • z.val)) (homogeneous r f.val) = _
    rw [map_smul, map_smul, LinearMap.smul_apply]
    rfl

/-- The descended exterior pairing of two relative cohomology classes. -/
def pairing : relativeLieAlgebraCohomology π s q →ₗ[ℂ] relativeLieAlgebraCohomology π s r →ₗ⋆[ℂ] ℂ :=
  (relativeCoboundaries π s q).liftQ (P.pairRight q r) (by
    intro z hz
    apply LinearMap.ext
    intro y
    obtain ⟨w, rfl⟩ := (relativeCoboundaries π s r).mkQ_surjective y
    exact P.left_zero z w hz)

theorem pairing_mkQ (z : relativeCocycles π s q) (w : relativeCocycles π s r) :
    P.pairing q r ((relativeCoboundaries π s q).mkQ z) ((relativeCoboundaries π s r).mkQ w) =
      exteriorPair P.σ P.B P.args (homogeneous q z.val) (homogeneous r w.val) := rfl

end ExteriorPairing
end Langlands.RealReductive.Zuckerman
