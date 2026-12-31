import Langlands.Stabilization.Local.WeightedPadic.LeviApartmentExtension
import Langlands.Endoscopy.SimultaneousTransfer.LeviCentralizer
import Langlands.Endoscopy.Weighted.TwistedRootDatumProof
import Langlands.GroupScheme.Rational.RootSupportFiniteness
import Langlands.GroupScheme.Dynamic.LieProof

/-! # A fixed regular direction for the ambient action -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy.SimultaneousTransfer
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u

namespace LeviApartmentExtension

private theorem generic {F : Type u} [Field F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {i : T.toGrp ⟶ G} (hi : IsMaximalSplitTorus i) (ζ ν : cocharacterLattice T)
    (h : ∀ χ ∈ relativeRoots i, latticePairing T χ ζ = 0 → latticePairing T χ ν ≠ 0) :
    ∃ n : ℤ, IsGenericCocharacter i (n • ζ + ν) := by
  have hfin := hi.isSplitSubtorus.1.finite_relativeRoots i
  obtain ⟨b, hb⟩ := (hfin.image (fun χ => |latticePairing T χ ν|)).bddAbove
  let n := |b| + 1
  refine ⟨n, fun χ hχ => ?_⟩
  rw [map_add, map_smul, smul_eq_mul]
  by_cases hz : latticePairing T χ ζ = 0
  · simpa only [hz, mul_zero, zero_add] using h χ hχ hz
  · have hlt : |latticePairing T χ ν| < n :=
      lt_of_le_of_lt ((hb (Set.mem_image_of_mem _ hχ)).trans (le_abs_self _))
        (lt_add_one _)
    have hn : 0 ≤ n := by unfold n; positivity
    have hl : n ≤ |n * latticePairing T χ ζ| := by
      rw [abs_mul, abs_of_nonneg hn]
      exact le_mul_of_one_le_right hn (by have := abs_pos.mpr hz; omega)
    intro he
    rw [eq_neg_of_add_eq_zero_left he, abs_neg] at hl
    exact hlt.not_ge hl

end LeviApartmentExtension

/-- Extend the corrected twist and move the given regular direction far enough
along the central cocharacter defining the parabolic. -/
theorem leviApartmentExtension : LeviApartmentExtensionStatement.{u} := by
  intro F _ _ G M _ _ _ _ α β L T t ht A
  let : Smooth G.X.hom := L.reductive.smooth
  let : Smooth M.X.hom := L.rational.isConnectedReductive.smooth
  let : Mono t.hom.hom.left := ht.isSplitSubtorus.mono
  let l := L.levi ≫ L.incl
  let i := t ≫ l
  obtain ⟨χ, hc, hf, hp⟩ := L.exists_invariantCocharacter
  obtain ⟨z, hz⟩ := ht.exists_factor_of_commute isSplitTorus_gm χ (hc.commute_values t)
  let ζ : cocharacterLattice T := Additive.ofMul z
  have hz' : CommGroupScheme.groupHom ζ ≫ t = χ := hz
  have hζ : ζ ≫ A.σ.hom = ζ := by
    apply Endoscopy.Weighted.TwistedRootDatum.cocharacter_cancel t
    change CommGroupScheme.groupHom ζ ≫ CommGroupScheme.groupHom A.σ.hom ≫ t = _
    rw [← A.compat, ← Category.assoc, hz', ← Category.assoc, hf, hc.comp_innerIso_hom]
  have he : CommGroupScheme.groupHom ζ ≫ i = χ ≫ l := by
    rw [show i = t ≫ l from rfl, ← Category.assoc, hz']
  have hj : (Dynamic.centralizer (CommGroupScheme.groupHom ζ ≫ i)).IsRepresentedBy l := by
    rw [he]
    exact L.leviRepresents χ hp
  have hi : IsMaximalSplitTorus i := by
    apply ht.comp_of_torusCentralizer_le_range L.leviClosed
    rw [hj.2]
    exact torusCentralizer_le_dynamicCentralizer i (CommGroupScheme.groupHom ζ)
  refine ⟨hi, ?_, ζ, hζ, hz'.symm ▸ hc, by rw [he]; exact hp, hj⟩
  have hroots := relativeRoots_centralizer_factor dynamicLie i t l rfl ζ hj
  obtain ⟨n, hn⟩ := LeviApartmentExtension.generic hi ζ A.ν (by
    intro ρ hρ h0
    apply A.generic
    rw [hroots]
    exact ⟨hρ, h0⟩)
  have hfix : (n • ζ + A.ν) ≫ A.σ.hom = n • ζ + A.ν := by
    rw [Preadditive.add_comp, Preadditive.zsmul_comp, hζ, A.fixed]
  have hcompat : i ≫ (adjointAt α (L.chart.j A.g)).hom = CommGroupScheme.groupHom A.σ.hom ≫ i := by
    change (t ≫ L.levi ≫ L.incl) ≫ _ = _
    rw [Category.assoc, ← L.leviSquare A.g]
    change t ≫ (β.hom ≫ (M.innerIso A.g).hom) ≫ l = CommGroupScheme.groupHom A.σ.hom ≫ t ≫ l
    rw [← Category.assoc, A.compat, Category.assoc]
  exact ⟨⟨L.chart.j A.g, A.σ, hcompat, _, hfix, hn⟩, rfl, rfl⟩

end Langlands.Stabilization.Local.WeightedPadic
