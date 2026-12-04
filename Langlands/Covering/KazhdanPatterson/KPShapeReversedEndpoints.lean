import Langlands.Covering.KazhdanPatterson.KPLeviReversedEndpoints
import Langlands.Representation.Filtration.MultiplicityTransportProof

/-! # Transporting the covered endpoint comparison to block-shape induction -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory SmoothRep
open GeneralLinear (BlockShape)
open Langlands.Classification (IsIrreducibleSocle IsIrreducibleHead)
open NormalizedTwoCocycle.Extension (inl projection)

attribute [local instance] trivialCoefficientAction

universe u

private theorem socle_comp_groupEquiv {G H V W : Type u} [Group G] [Group H]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {π : Representation ℂ G W}
    (h : IsIrreducibleSocle ρ π) (e : H ≃* G) :
    IsIrreducibleSocle (ρ.comp e.toMonoidHom) (π.comp e.toMonoidHom) := by
  obtain ⟨hi, j, hj, hu⟩ := h
  let j' : Representation.IntertwiningMap (π.comp e.toMonoidHom) (ρ.comp e.toMonoidHom) :=
    ⟨j.toLinearMap, fun g => j.isIntertwining' (e g)⟩
  refine ⟨(CuspidalSupport.isIrreducible_comp_iff π e.toMonoidHom e.surjective).mpr hi, j', hj, ?_⟩
  intro W' _ _ π' hi' k hk
  let k₀ : Representation.IntertwiningMap (π'.comp e.symm.toMonoidHom) ρ :=
    ⟨k.toLinearMap, fun g => by
      simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
        using k.isIntertwining' (e.symm g)⟩
  exact hu W' _ ((CuspidalSupport.isIrreducible_comp_iff π' e.symm.toMonoidHom
    e.symm.surjective).mpr hi') k₀ hk

private theorem head_comp_groupEquiv {G H V W : Type u} [Group G] [Group H]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {π : Representation ℂ G W}
    (h : IsIrreducibleHead ρ π) (e : H ≃* G) :
    IsIrreducibleHead (ρ.comp e.toMonoidHom) (π.comp e.toMonoidHom) := by
  obtain ⟨hi, q, hq, hu⟩ := h
  let q' : Representation.IntertwiningMap (ρ.comp e.toMonoidHom) (π.comp e.toMonoidHom) :=
    ⟨q.toLinearMap, fun g => q.isIntertwining' (e g)⟩
  refine ⟨(CuspidalSupport.isIrreducible_comp_iff π e.toMonoidHom e.surjective).mpr hi, q', hq, ?_⟩
  intro W' _ _ π' hi' p hp
  let p₀ : ρ.IntertwiningMap (π'.comp e.symm.toMonoidHom) :=
    ⟨p.toLinearMap, fun g => by
      simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
        using p.isIntertwining' (e.symm g)⟩
  exact hu W' _ ((CuspidalSupport.isIrreducible_comp_iff π' e.symm.toMonoidHom
    e.symm.surjective).mpr hi') p₀ hp

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  {I : Finset (Fin (r - 1))} {B : BlockShape r}

set_option maxHeartbeats 1500000 in
/-- The two-order endpoint criterion on covered standard Levis gives the actual
genuine endpoints of the corresponding block-shape inductions. -/
theorem kpShapeInductions_commonEndpoints :
    letI := D.topology
    ∀ (e : kpStandardLevi σ Finset.univ ≃ₜ* σ.Extension)
      (eB : kpStandardLevi σ I ≃ₜ* leviPreimage B σ),
    let Ind := kpLeviInduction.{u, u} σ D hn (Finset.subset_univ I)
    let J := kpLeviJacquet.{u, u} σ D hn (Finset.subset_univ I)
    (∀ A : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B,
      pullback e ((kpNormalizedInduction σ D hn ε B).obj A).obj ≅
        Ind.obj (pullback eB A.obj)) →
    (∀ Y : KPGenuineSmoothRep.{u, u} σ D.topology ε,
      pullback eB ((kpNormalizedJacquet σ D hn ε B).obj Y).obj ≅
        J.obj (pullback e Y.obj)) →
    ∀ (A A' : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B),
      A.obj.IsIrreducible → A'.obj.IsIrreducible →
      let T := pullback eB A.obj
      let T' := pullback eB A'.obj
      let P := (kpNormalizedInduction σ D hn ε B).obj A
      let Q := (kpNormalizedInduction σ D hn ε B).obj A'
      HaveSameJordanHolderFactors (Ind.obj T).obj (Ind.obj T').obj →
      HasJordanHolderMultiplicity (J.obj (Ind.obj T)).obj T.obj 1 →
      HasJordanHolderMultiplicity (J.obj (Ind.obj T')).obj T'.obj 1 →
      (∀ Y : KPGenuineSmoothRep.{u, u} σ D.topology ε, ∀ q : Q.obj ⟶ Y.obj, q ≠ 0 →
        IsSubquotient A.obj ((kpNormalizedJacquet σ D hn ε B).obj Y).obj) →
      (∀ Y : KPGenuineSmoothRep.{u, u} σ D.topology ε, ∀ q : P.obj ⟶ Y.obj, q ≠ 0 →
        IsSubquotient A'.obj ((kpNormalizedJacquet σ D hn ε B).obj Y).obj) →
      (∃ Z : KPGenuineSmoothRep.{u, u} σ D.topology ε,
        IsIrreducibleSocle P.obj.representation Z.obj.representation ∧
        HasJordanHolderMultiplicity P.obj.obj Z.obj.obj 1 ∧
        IsIrreducibleHead Q.obj.representation Z.obj.representation) ∧
      (∃ L : KPGenuineSmoothRep.{u, u} σ D.topology ε,
        IsIrreducibleHead P.obj.representation L.obj.representation ∧
        HasJordanHolderMultiplicity P.obj.obj L.obj.obj 1 ∧
        IsIrreducibleSocle Q.obj.representation L.obj.representation) := by
  let : TopologicalSpace σ.Extension := D.topology
  intro e eB Ind J hInd hJacq A A' hA hA' T T' P Q hPQ hJP hJQ hdetQ hdetP
  let E := pullbackFunctor.{u, u, u} e.symm
  let iP : pullback e P.obj ≅ Ind.obj T := hInd A
  let iQ : pullback e Q.obj ≅ Ind.obj T' := hInd A'
  let cP : P.obj ≅ E.obj (Ind.obj T) := (pullbackSymmIso e P.obj).symm ≪≫ E.mapIso iP
  let cQ : Q.obj ≅ E.obj (Ind.obj T') := (pullbackSymmIso e Q.obj).symm ≪≫ E.mapIso iQ
  have hT : T.IsIrreducible :=
    (CuspidalSupport.isIrreducible_comp_iff A.obj.representation eB.toMonoidHom eB.surjective).mpr hA
  have hT' : T'.IsIrreducible :=
    (CuspidalSupport.isIrreducible_comp_iff A'.obj.representation eB.toMonoidHom eB.surjective).mpr hA'
  have hdet (U : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B)
      (V : KPGenuineSmoothRep.{u, u} σ D.topology ε) (V' : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ Finset.univ))
      (c : V.obj ≅ E.obj V')
      (hh : ∀ Y : KPGenuineSmoothRep.{u, u} σ D.topology ε, ∀ q : V.obj ⟶ Y.obj, q ≠ 0 →
        IsSubquotient U.obj ((kpNormalizedJacquet σ D hn ε B).obj Y).obj)
      (W : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ Finset.univ)) (hW : W.IsIrreducible)
      (q : V' ⟶ W) (hq : Function.Surjective (hom q)) :
      IsSubquotient (pullback eB U.obj) (J.obj W) := by
    let q₀ := c.hom ≫ E.map q
    have hq₀ : Function.Surjective (hom q₀) := hq.comp (equivOfIso c).surjective
    let Y : KPGenuineSmoothRep.{u, u} σ D.topology ε :=
      ⟨E.obj W, GenuineSmoothRep.property_of_surjective (inl σ) ε q₀ hq₀ V.property⟩
    let : W.representation.IsIrreducible := hW
    let : Nontrivial W := CuspidalSupport.nontrivial_of_isIrreducible W.representation
    have hq₀n : q₀ ≠ 0 := by
      intro hz
      have hsurj := hq₀
      rw [hz] at hsurj
      let : Nontrivial (E.obj W) := by
        change Nontrivial W
        infer_instance
      obtain ⟨w, hw⟩ := exists_ne (0 : E.obj W)
      obtain ⟨v, hv⟩ := hsurj w
      change (0 : E.obj W) = w at hv
      exact hw hv.symm
    have h := (hh Y q₀ hq₀n).pullback eB
    exact h.of_iso_right (hJacq Y ≪≫
      J.mapIso (pullbackSymmIso e.symm W))
  obtain ⟨⟨Z, hZs, hZm, hZh⟩, ⟨L, hLh, hLm, hLs⟩⟩ :=
    kpLeviInductions_commonEndpoints σ D hn (Finset.subset_univ I) T T' hT hT' hPQ hJP hJQ
      (hdet A Q _ cQ hdetQ) (hdet A' P _ cP hdetP)
  have hZm₀ (W : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ Finset.univ))
      (hW : HasJordanHolderMultiplicity (Ind.obj T).obj W.obj 1) :
      HasJordanHolderMultiplicity P.obj.obj (E.obj W).obj 1 := by
    have hh := (groupEquivJordanHolderMultiplicityTransport ℂ (kpStandardLevi σ Finset.univ)
      σ.Extension e.symm.toMulEquiv (Ind.obj T).obj W.obj 1).mp hW
    exact (equivJordanHolderMultiplicityTransport ℂ σ.Extension
      (E.obj (Ind.obj T)).obj P.obj.obj (E.obj W).obj (E.obj W).obj
      (equivOfIso cP.symm) (Representation.Equiv.refl _) 1).mp hh
  have hZs' := IsIrreducibleSocle.of_equiv (equivOfIso cP.symm)
    (socle_comp_groupEquiv hZs e.symm.toMulEquiv)
  have hLs' := IsIrreducibleSocle.of_equiv (equivOfIso cQ.symm)
    (socle_comp_groupEquiv hLs e.symm.toMulEquiv)
  have hgZ := hZs'
  have hgL := hLs'
  obtain ⟨_, j, hj, _⟩ := hgZ
  obtain ⟨_, j', hj', _⟩ := hgL
  let Z₀ : KPGenuineSmoothRep.{u, u} σ D.topology ε :=
    ⟨E.obj Z, GenuineSmoothRep.property_of_injective (inl σ) ε (ofHom j) hj P.property⟩
  let L₀ : KPGenuineSmoothRep.{u, u} σ D.topology ε :=
    ⟨E.obj L, GenuineSmoothRep.property_of_injective (inl σ) ε (ofHom j') hj' Q.property⟩
  exact ⟨⟨Z₀, hZs', hZm₀ Z hZm, IsIrreducibleHead.of_equiv (equivOfIso cQ.symm)
    (head_comp_groupEquiv hZh e.symm.toMulEquiv)⟩,
    ⟨L₀, IsIrreducibleHead.of_equiv (equivOfIso cP.symm)
      (head_comp_groupEquiv hLh e.symm.toMulEquiv), hZm₀ L hLm, hLs'⟩⟩

end Langlands.KazhdanPatterson
