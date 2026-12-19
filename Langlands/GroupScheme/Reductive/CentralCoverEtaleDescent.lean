import Langlands.GroupScheme.Reductive.CentralCoverLocalCriteria
import Langlands.GroupScheme.Reductive.SemisimpleCentralRigidity
import Langlands.GroupScheme.Descent.EtaleEffectivity
import Langlands.GroupScheme.Descent.EtaleHomDescent
import Langlands.GroupScheme.Descent.EtaleReflection

/-! # Étale descent of simply connected central covers -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.GroupScheme

open Descent

variable {S U : Scheme.{u}} (p : U ⟶ S) {G : GroupScheme S}

/-- An overlap isomorphism of a simply connected central cover of the pulled-back group which
lifts the canonical overlap identification of that group satisfies the cocycle condition.
Both sides of the cocycle lift the same canonical isomorphism on the triple overlap, so they
agree by rigidity through central kernels. -/
theorem Descent.cocycle_of_centralCover_lift {𝒞 : GroupScheme U} (h𝒞 : IsReductive 𝒞)
    (hsc : IsFibrewiseSimplyConnected 𝒞) (π : 𝒞 ⟶ (GroupScheme.baseChange p).obj G)
    (hπ : IsCentralIsogeny π) (e : OverlapIso p 𝒞)
    (he : e.hom ≫ (GroupScheme.baseChange (snd p)).map π =
      (GroupScheme.baseChange (fst p)).map π ≫ (canonicalOverlap p G).hom) :
    Cocycle e := by
  have hpull : ∀ {T : Scheme.{u}} (q : T ⟶ Overlap p) {r s : T ⟶ U}
      (hr : q ≫ fst p = r) (hs : q ≫ snd p = s),
      pullHom q hr hs e.hom ≫ (GroupScheme.baseChange s).map π =
        (GroupScheme.baseChange r).map π ≫ pullHom q hr hs (canonicalOverlap p G).hom := by
    intro T q r s hr hs
    rw [← pullHom_map q (snd p) s hs π, ← pullHom_comp, he, pullHom_comp, pullHom_map]
  have hcan := (canonicalDatum p G).cocycle
  change pullHom (p12 p) rfl rfl (canonicalOverlap p G).hom ≫
      pullHom (p23 p) (p23_fst p) rfl (canonicalOverlap p G).hom =
    pullHom (p13 p) (p13_fst p) (p13_snd p) (canonicalOverlap p G).hom at hcan
  apply eq_of_comp_eq_of_isCentral_kernelι (h𝒞.baseChange (p1 p))
    (fun x => (hsc.baseChange (p1 p) x).isSemisimple)
    ((GroupScheme.baseChange (p3 p)).map π) (hπ.baseChange (p3 p)).isCentral_kernelι
  change (pullHom (p12 p) rfl rfl e.hom ≫ pullHom (p23 p) (p23_fst p) rfl e.hom) ≫ _ =
    pullHom (p13 p) (p13_fst p) (p13_snd p) e.hom ≫ _
  rw [Category.assoc, hpull, ← Category.assoc, hpull, hpull, Category.assoc, hcan]

/-- **Étale descent of simply connected central covers.** Let `p : U ⟶ S` be surjective and
étale and let `G` be reductive over `S`. Suppose the pulled-back group `G_U` has a central
isogeny `π : 𝒞 ⟶ G_U` from a reductive group scheme `𝒞` with simply connected geometric
fibres, and that on `U ×_S U` the two pullbacks of `𝒞` are isomorphic compatibly with the
canonical identification of the two pullbacks of `G_U`. Then `G` itself admits a central
isogeny from a reductive group scheme with simply connected geometric fibres. -/
theorem exists_simplyConnectedCentralCover_of_overlapLift [Etale p] [Surjective p]
    (hG : IsReductive G) (𝒞 : GroupScheme U) (h𝒞 : IsReductive 𝒞)
    (hsc : IsFibrewiseSimplyConnected 𝒞) (π : 𝒞 ⟶ (GroupScheme.baseChange p).obj G)
    (hπ : IsCentralIsogeny π)
    (hlift : ∃ e : OverlapIso p 𝒞, e.hom ≫ (GroupScheme.baseChange (snd p)).map π =
      (GroupScheme.baseChange (fst p)).map π ≫ (canonicalOverlap p G).hom) :
    ∃ (C : GroupScheme S) (πC : C ⟶ G),
      IsReductive C ∧ IsFibrewiseSimplyConnected C ∧ IsCentralIsogeny πC := by
  obtain ⟨e, he⟩ := hlift
  let D : Datum p 𝒞 := ⟨e, Descent.cocycle_of_centralCover_lift p h𝒞 hsc π hπ e he⟩
  have : IsAffineHom 𝒞.X.hom := h𝒞.isAffineHom
  let s := D.etaleSolution
  have hcomp : Compatible D (canonicalDatum p G) π := he.symm
  let πC : s.obj ⟶ G := Solution.descendHomOfEtale s (canonicalSolution p G) π hcomp
  have hπC : (GroupScheme.baseChange p).map πC = s.iso.hom ≫ π := by
    have h := Solution.baseChange_descendHomOfEtale s (canonicalSolution p G) π hcomp
    exact (Category.comp_id _).symm.trans h
  have hred : IsReductive s.obj :=
    IsReductive.of_baseChange_of_etale p (IsReductive.of_iso s.iso h𝒞)
  refine ⟨s.obj, πC, hred, ?_, ?_⟩
  · apply IsFibrewiseSimplyConnected.of_forall_exists_baseChange
    intro x
    obtain ⟨y, hy⟩ := (inferInstance : Surjective p).surj x
    refine ⟨U, p, y, hy, ?_⟩
    intro v
    exact (hsc v).of_iso ((GroupScheme.baseChange (geometricPoint U v)).mapIso s.iso)
  · apply isCentralIsogeny_of_forall_exists_baseChange hred hG
    intro x
    obtain ⟨y, hy⟩ := (inferInstance : Surjective p).surj x
    refine ⟨U, p, y, hy, ?_⟩
    rw [hπC, isCentralIsogeny_iso_comp_iff]
    exact hπ

end Langlands.GroupScheme
