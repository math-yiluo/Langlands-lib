import Langlands.Endoscopy.Weighted.RelativeLeviRoots
import Langlands.Endoscopy.Weighted.RealDualTorusProof

/-! # Completeness of the real description of relative Levi root sets -/

namespace Langlands.Endoscopy.Weighted

open Nonstandard Multiplicative

universe u

variable {E : Type u} [AddCommGroup E] [Module ℝ E] {D : BasedDatum.{0,0,0}} {I : Type}

/-- Membership in the part of a space cut out by characters. -/
private theorem mem_cutByCoroots' {B : BasedDatum.{0,0,0}} {a : E →ₗ[ℝ] DualDirections B}
    {R : Submodule ℝ E} {Φ : Set B.Y} {x : E} :
    x ∈ cutByCoroots B a R Φ ↔ x ∈ R ∧ ∀ y ∈ Φ, a x y = 0 :=
  Iff.rfl

/-- A larger space has fewer roots vanishing on it. -/
private theorem zeroRoots_antitone (a : E →ₗ[ℝ] DualDirections D) (b : I → D.Y)
    {U V : Submodule ℝ E} (h : U ≤ V) : zeroRoots D a b V ⊆ zeroRoots D a b U :=
  fun _ hi x hx => hi x (h hx)

/-- The space of a root set lies in `R` and has exactly these roots. -/
private theorem space_roots {a : E →ₗ[ℝ] DualDirections D} {b : I → D.Y}
    {R : Submodule ℝ E} (L : RelativeLeviRoots D a b R) :
    L.space ≤ R ∧ L.roots = zeroRoots D a b L.space := by
  obtain ⟨U, hU, hJ⟩ := L.property
  refine ⟨fun x hx => (mem_cutByCoroots'.mp hx).1, Set.Subset.antisymm ?_ ?_⟩
  · intro i hi x hx
    exact (mem_cutByCoroots'.mp hx).2 (b i) ⟨i, hi, rfl⟩
  · have hle : U ≤ L.space := by
      intro x hx
      refine mem_cutByCoroots'.mpr ⟨hU hx, ?_⟩
      rintro _ ⟨i, hi, rfl⟩
      have hi' : i ∈ zeroRoots D a b U := by
        rw [← hJ]
        exact hi
      exact hi' x hx
    change zeroRoots D a b L.space ⊆ L.val
    rw [hJ]
    exact zeroRoots_antitone a b hle

/-- Smaller subgroups have fewer equations, hence more real directions. -/
private theorem torusDirections_mono {S Z : Subgroup (DualTorus D)} (h : S ≤ Z) :
    torusDirections D S ≤ torusDirections D Z :=
  fun _ hv y hy => hv y (fun t ht => hy t (h ht))

/-- The lattice of integral characters vanishing on real directions is saturated. -/
private theorem latticeSaturation_vanishingLattice (W : Submodule ℝ (DualDirections D)) :
    latticeSaturation (vanishingLattice D W) = vanishingLattice D W := by
  refine le_antisymm ?_ (le_latticeSaturation _)
  rintro y ⟨n, hn, hy⟩ v hv
  apply (nsmul_eq_zero_iff_right hn.ne').mp
  rw [← map_nsmul]
  exact hy v hv

/-- The root set of a subspace `U ≤ R` is cut out by the subtorus attached to
the directions `a(U)`. -/
private theorem isSubtorusCentralizer_zeroRoots (a : E →ₗ[ℝ] DualDirections D)
    (b : I → D.Y) (R : Submodule ℝ E) (Z : Subgroup (DualTorus D)) (hZ : IsTorusKernel D Z)
    (hRZ : R.map a = torusDirections D Z) (U : Submodule ℝ E) (hU : U ≤ R) :
    IsSubtorusCentralizer D Z b (zeroRoots D a b U) := by
  obtain ⟨A, rfl⟩ := hZ
  let W := U.map a
  let Λ := vanishingLattice D W
  refine ⟨latticeAnnihilator Λ, ?_, ⟨Λ, rfl⟩, ?_, ?_⟩
  · intro t ht k hk
    apply ht k
    intro v hv
    have hvR : v ∈ torusDirections D (latticeAnnihilator A) := hRZ ▸ Submodule.map_mono hU hv
    exact (mem_torusDirections_latticeAnnihilator D A v).mp hvR k.toAdd hk
  · rw [dualNeutral_latticeAnnihilator, latticeSaturation_vanishingLattice]
  · ext i
    constructor
    · intro hi t ht
      apply ht (ofAdd (b i))
      rintro _ ⟨x, hx, rfl⟩
      exact hi x hx
    · intro hi x hx
      have hdir : a x ∈ torusDirections D (latticeAnnihilator Λ) :=
        (mem_torusDirections_latticeAnnihilator D Λ (a x)).mpr
          (fun y hy => hy (a x) ⟨x, hx, rfl⟩)
      exact hdir (b i) hi

/-- A root set cut out by a connected subtorus of `Z` is the root set of the
subspace of `R` mapped into the directions of that subtorus. -/
private theorem exists_roots_of_isSubtorusCentralizer (a : E →ₗ[ℝ] DualDirections D)
    (b : I → D.Y) (R : Submodule ℝ E) (Z : Subgroup (DualTorus D))
    (hRZ : R.map a = torusDirections D Z) (J : Set I) (hJ : IsSubtorusCentralizer D Z b J) :
    ∃ L : RelativeLeviRoots D a b R, L.roots = J := by
  obtain ⟨S, hSZ, ⟨B, rfl⟩, hn, rfl⟩ := hJ
  let T := torusDirections D (latticeAnnihilator B)
  let U := R ⊓ T.comap a
  refine ⟨⟨zeroRoots D a b U, U, inf_le_left, rfl⟩, ?_⟩
  change zeroRoots D a b U = _
  ext i
  constructor
  · intro hi t ht
    have hb : b i ∈ latticeSaturation B := by
      rw [← vanishingLattice_torusDirections D B]
      intro v hv
      have hvZ : v ∈ R.map a := hRZ ▸ torusDirections_mono hSZ hv
      obtain ⟨x, hxR, rfl⟩ := hvZ
      exact hi x (Submodule.mem_inf.mpr ⟨hxR, hv⟩)
    have ht' : t ∈ latticeAnnihilator (latticeSaturation B) := by
      rw [← dualNeutral_latticeAnnihilator, hn]
      exact ht
    exact ht' (ofAdd (b i)) hb
  · intro hi x hx
    exact (Submodule.mem_inf.mp hx).2 (b i) hi

/-- Waldspurger, *À propos du lemme fondamental pondéré tordu*, §6.3: the root
sets of centralizers of subspaces of `R` are finite in number, are recovered from
their spaces, and are exactly the root sets of connected subtori of `Z`. -/
theorem relativeLeviRoots (D : BasedDatum.{0,0,0}) (I : Type) [Finite I]
    (E : Type u) [AddCommGroup E] [Module ℝ E] : RelativeLeviRootsStatement D I E := by
  intro a b R
  have hspace : ∀ L : RelativeLeviRoots D a b R,
      L.space ≤ R ∧ L.roots = zeroRoots D a b L.space := space_roots
  refine ⟨Subtype.finite, fun L L' h => Subtype.ext ?_, hspace, ?_, ?_⟩
  · exact ((hspace L).2.trans (congrArg (zeroRoots D a b) h)).trans (hspace L').2.symm
  · intro U hU
    change zeroRoots D a b (U ⊓ R) = _
    rw [inf_eq_left.mpr hU]
  · intro Z hZ hRZ J
    constructor
    · rintro ⟨L, rfl⟩
      obtain ⟨U, hU, hJ⟩ := L.property
      change IsSubtorusCentralizer D Z b L.val
      rw [hJ]
      exact isSubtorusCentralizer_zeroRoots a b R Z hZ hRZ U hU
    · exact exists_roots_of_isSubtorusCentralizer a b R Z hRZ J

end Langlands.Endoscopy.Weighted
