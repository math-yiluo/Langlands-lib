import Langlands.Endoscopy.Weighted.PrimeToFixed
import Langlands.Endoscopy.Weighted.ShiftCentralizer
import Langlands.Endoscopy.Weighted.IntegralFixedReductionProof
import Langlands.GroupScheme.IdentityComponent

/-! # Connected fixed families land in the neutral fixed group -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme

variable {K : Type u} [Field K] {G D : GroupScheme (Spec (CommRingCat.of K))}

/-- Let `α` be an automorphism of an affine group `G` locally of finite type over a field `K` of
characteristic zero, and `i : D ⟶ G` its neutral fixed group. A morphism `g : P ⟶ G` from a
connected `K`-scheme `P` that is fixed by `α` and sends a rational point `a` of `P` to `1` maps
every rational point of `P` into `D(K)`. -/
theorem IsConnectedFixed.exists_eq_of_connected [CharZero K] [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {α : Aut G} {i : D ⟶ G} (hi : IsConnectedFixed α i)
    {P : Over (Spec (CommRingCat.of K))} [ConnectedSpace P.left] (g : P ⟶ G.X)
    (hg : g ≫ α.asIso.hom.hom.hom = g) (a : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ P)
    (ha : a ≫ g = η[G.X]) (p : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ P) :
    ∃ d : rationalPoints D, rationalPoints.map i d = p ≫ g := by
  obtain ⟨hD, C, f, j, hf, hj, hjf⟩ := hi
  obtain ⟨H, h, hh, -, hHs, hHa⟩ := exists_smooth_fixed α.asIso
  -- Compare the representative `C` with the smooth closed representative `H`.
  have hfH : (endomorphismFixedSubgroup α.asIso.hom) ≤
      (endomorphismFixedSubgroup α.asIso.hom).comap (𝟙 G) := by
    intro T x hx
    simpa using hx
  let r : C ⟶ H := hf.restrictionHom hh (𝟙 G) hfH
  let r' : H ⟶ C := hh.restrictionHom hf (𝟙 G) hfH
  have hr : r ≫ h = f := by
    simpa using hf.restrictionHom_comp hh (𝟙 G) hfH
  have hr' : r' ≫ f = h := by
    simpa using hh.restrictionHom_comp hf (𝟙 G) hfH
  have hmono_f : Mono f.hom.hom := hf.1
  have hmono_h : Mono h.hom.hom := hh.1
  have hrr' : r ≫ r' = 𝟙 C := by
    apply Grp.hom_ext
    apply (cancel_mono f.hom.hom).1
    rw [← Grp.comp_hom_hom, ← Grp.comp_hom_hom, Category.assoc, hr', hr, Category.id_comp]
  have hr'r : r' ≫ r = 𝟙 H := by
    apply Grp.hom_ext
    apply (cancel_mono h.hom.hom).1
    rw [← Grp.comp_hom_hom, ← Grp.comp_hom_hom, Category.assoc, hr, hr', Category.id_comp]
  let e : C ≅ H := ⟨r, r', hrr', hr'r⟩
  have : IsIso r.hom.hom.left := by
    change IsIso ((Grp.forget _ ⋙ Over.forget _).mapIso e).hom
    infer_instance
  let jH : D ⟶ H := j ≫ r
  have : IsOpenImmersion jH.hom.hom.left := by
    change IsOpenImmersion (j.hom.hom.left ≫ r.hom.hom.left)
    infer_instance
  have : IsClosedImmersion jH.hom.hom.left := isClosedImmersion_of_isOpenImmersion_of_field jH
  have hrange := IdentityComponent.range_eq_identitySet H jH
  -- Lift `g` to the representative `H`.
  have hgmem : g ∈ (endomorphismFixedSubgroup α.asIso.hom).carrier P :=
    (mem_endomorphismFixedSubgroup _ g).2 hg
  rw [← hh.2, SubgroupFunctor.mem_range] at hgmem
  obtain ⟨g', hg'⟩ := hgmem
  have ha' : a ≫ g' = η[H.X] := by
    apply (cancel_mono h.hom.hom).1
    rw [Category.assoc, hg', ha, IsMonHom.one_hom]
  have hsub := IdentityComponent.range_subset_identitySet H g' a ha'
  rw [← hrange] at hsub
  have hp : Set.range (p ≫ g').left ⊆ Set.range jH.hom.hom.left := by
    rintro _ ⟨x, rfl⟩
    exact hsub ⟨p.left x, by rw [Over.comp_left, Scheme.Hom.comp_apply]⟩
  have hfac := FiniteEtaleImage.liftOver_fac jH.hom.hom (p ≫ g') hp
  have hi' : i.hom.hom = jH.hom.hom ≫ h.hom.hom := by
    rw [← hjf, ← hr, ← Category.assoc, Grp.comp_hom_hom]
  refine ⟨FiniteEtaleImage.liftOver jH.hom.hom (p ≫ g') hp, ?_⟩
  rw [rationalPoints.map_apply, hi', ← Category.assoc, hfac, Category.assoc, hg']

end Langlands.Endoscopy.Weighted
