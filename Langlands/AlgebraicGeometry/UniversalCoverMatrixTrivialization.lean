/-
The stalk coordinate calculation is adapted from
`AlgebraicGeometry.Scheme.UniversalCovers.exists_lisseSheaf_rep` in weil-conjectures
(https://github.com/formal-arithmetic-geometry/weil-conjectures) at commit
a25955cde4f85f67bef3149a6efc3efe20c22132, file
`WeilConjectures/SixFunctors/ProEtale/Adic/LisseMonodromyCoverRepresentation.lean`,
Copyright (c) 2026 Claude, Apache License 2.0. See licenses/WeilConjectures/LICENSE.
Modified in Langlands-lib, 3 December 2026, to extract the stalk basis and transport
calculation and compare the lisse sheaf descended from a loop cocycle with a supplied
lisse sheaf in its given stalk basis.
-/
import Langlands.MathlibBase
import WeilConjectures.SixFunctors.ProEtale.Adic.LisseMonodromyExtension
import WeilConjectures.SixFunctors.ProEtale.Adic.LisseMonodromyCoverRepresentation

/-!
# Stalk coordinates for a loop cocycle

A trivialization on the universal cover gives coordinates on the geometric
stalk. When the transition matrix is a loop cocycle, restriction along the
inverse transport computes the monodromy in those coordinates.
-/

noncomputable section

universe u

open CategoryTheory Limits Matrix AlgebraicGeometry
open AlgebraicGeometry.Scheme.FiniteEtale AlgebraicGeometry.Scheme.UniversalCovers
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.AdicSheaf

attribute [local instance] Abelian.hasFiniteBiproducts

namespace Langlands.AlgebraicGeometry

section Coordinates

variable {ℓ : ℕ} [Fact ℓ.Prime] {Y : Scheme.{u}} {Ω : Type u} [Field Ω]
  {U : Scheme.UniversalCovers Y Ω} (t : Spec (.of (AlgebraicClosure Ω)) ⟶ Y)
  (G : LisseSheaf ℓ Y) {n : ℕ}
  (ε : (U.proj t)^*ᵃ[ℓ].obj G.obj ≅ ⨁ fun _ : Fin n ↦ unit ℓ (U.cover t))

/-- Convert a vector in a trivialization of the universal cover into a stalk vector
by taking the associated constant section and restricting it to the geometric point. -/
def coverStalkCoordinates :
    (Fin n → PadicAlgCl ℓ) →ₗ[PadicAlgCl ℓ] LisseMonodromy.StalkSpace t G :=
  ((WeilCoefficients.toModuleCat ℓ).map ((U.ptRes ℓ t).app G.obj.X)).hom ∘ₗ
    ((WeilCoefficients.toModuleCat ℓ).map ((Sheaf.Γ _ _).map (trivId ε).inv.hom)).hom ∘ₗ
      constSectionLinearMap (U.cover t) n

variable
  (hU : ∀ (y : Spec (.of (AlgebraicClosure Ω)) ⟶ Y) (F : LisseSheaf ℓ Y), ∃ m : ℕ,
    Nonempty ((U.proj y)^*ᵃ[ℓ].obj F.obj ≅ ⨁ fun _ : Fin m ↦ unit ℓ (U.cover y)))

include hU in
/-- Restriction of constant sections is bijective in a trivialization on the universal
cover. -/
theorem bijective_coverStalkCoordinates :
    Function.Bijective (coverStalkCoordinates t G ε) := by
  have := U.connectedSpace t
  have := isIso_ptRes_app hU t G
  exact (ConcreteCategory.bijective_of_isIso ((U.ptRes ℓ t).app G.obj.X)).comp
    ((ConcreteCategory.bijective_of_isIso ((Sheaf.Γ _ _).map (trivId ε).inv.hom)).comp
      bijective_constSection)

variable (R : Aut (fiber t) →* Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))
  (hR : ∀ i j, Continuous fun g ↦ R g i j)

set_option maxHeartbeats 5000000 in
private theorem transition_inverseTransport
    (hε : transitionMatrix ε (pullback.fst (U.proj t) (U.proj t))
      (pullback.snd (U.proj t) (U.proj t)) pullback.condition = loopMatrix (U := U) t R hR)
    (g : Aut (fiber t)) :
    transitionMatrix ε ((U.transport g.asIso).inv ≫ 𝟙 _) (𝟙 _)
      (by rw [Category.comp_id, U.transport_inv_proj g.asIso, Category.id_comp]) =
      (R g).map (algebraMap _ _) := by
  let transport := (U.transport g.asIso).inv
  have htransport : transport ≫ U.proj t = U.proj t := U.transport_inv_proj g.asIso
  let graph : U.cover t ⟶ pullback (U.proj t) (U.proj t) :=
    pullback.lift (transport ≫ 𝟙 _) (𝟙 _) (by rw [Category.comp_id, Category.id_comp, htransport])
  have hfst : graph ≫ pullback.fst _ _ = transport ≫ 𝟙 _ := pullback.lift_fst _ _ _
  have hsnd : graph ≫ pullback.snd _ _ = 𝟙 _ := pullback.lift_snd _ _ _
  have : WeaklyEtale (graph ≫ pullback.snd _ _) := by rw [hsnd]; infer_instance
  have : WeaklyEtale (U.proj t) := U.weaklyEtale_proj t
  have : WeaklyEtale graph := WeaklyEtale.of_comp graph (pullback.snd (U.proj t) (U.proj t))
  rw [transitionMatrix_congr ε hfst.symm hsnd.symm _
      (by rw [Category.assoc, Category.assoc, pullback.condition]),
    transitionMatrix_comp ε graph _ _ pullback.condition _, hε]
  ext i j : 1
  refine Subtype.ext (ContinuousMap.ext fun x ↦ ?_)
  simp only [Matrix.map_apply, PadicAlgCl.locallyFiniteFunctionsComp_apply_coe,
    ContinuousMap.comp_apply, loopMatrix_apply]
  rw [loop_apply_of_eq_comp t graph (transport ≫ 𝟙 _) g
    (pullback.hom_ext (by simp [graph, graph_fst]) (by simp [graph, graph_snd, transport]))]
  rfl

set_option maxHeartbeats 6000000 in
/-- The monodromy in the stalk coordinates of a loop-cocycle trivialization is the
matrix action used in that cocycle. -/
theorem coverStalkCoordinates_intertwines
    (hε : transitionMatrix ε (pullback.fst (U.proj t) (U.proj t))
      (pullback.snd (U.proj t) (U.proj t)) pullback.condition = loopMatrix (U := U) t R hR)
    (g : Aut (fiber t)) (c : Fin n → PadicAlgCl ℓ) :
    (U.lisseMonodromy hU).rep t G g (coverStalkCoordinates t G ε c) =
      coverStalkCoordinates t G ε (R g *ᵥ c) := by
  rw [LisseMonodromy.rep_apply, LisseMonodromy.monoLinear, lisseMonodromy_mono]
  change ((monoIso hU g.asIso).hom.app G).hom (((U.ptRes ℓ t).app G.obj.X).hom _) = _
  erw [monoIso_hom_app_ptRes_apply hU g.asIso G, transportRes_hom_app]
  change ((U.ptRes ℓ t).app G.obj.X).hom _ = ((U.ptRes ℓ t).app G.obj.X).hom _
  congr 1
  let h := (U.transport g.asIso).inv
  have he : h ≫ U.proj t = U.proj t := U.transport_inv_proj g.asIso
  have transition := transition_inverseTransport t G ε R hR hε g
  have key := resOver_freeSection ε h he fun i ↦ algebraMap _ _ (c i)
  change _ = freeSection (transitionMatrix ε (h ≫ 𝟙 _) (𝟙 _) (by
    rw [Category.comp_id, he, Category.id_comp]) *ᵥ
      fun i ↦ PadicAlgCl.locallyFiniteFunctionsComp ℓ h.base.hom (algebraMap _ _ (c i))) at key
  rw [transition] at key
  let scalar := algebraMap (PadicAlgCl ℓ) (PadicAlgCl.locallyFiniteFunctions ℓ (U.cover t))
  have hmap : (R g).map scalar *ᵥ (fun i ↦ scalar (c i)) = fun i ↦ scalar ((R g *ᵥ c) i) :=
    funext fun i ↦ (RingHom.map_mulVec scalar (R g) c i).symm
  change _ = freeSection ((R g).map scalar *ᵥ fun i ↦ scalar (c i)) at key
  rw [hmap] at key
  let sections := Sheaf.Γ (Scheme.ProEt.topology (U.cover t)) (WeilCoefficients.{u} ℓ)
  have hinv (x : sections.obj ((U.proj t)^*ᵃ[ℓ].obj G.obj).X) :
      (sections.map (trivId ε).inv.hom).hom ((sections.map (trivId ε).hom.hom).hom x) = x := by
    rw [← ModuleCat.comp_apply, ← Functor.map_comp, ← Mod.comp_hom', Iso.hom_inv_id,
      Mod.id_hom']
    rw [CategoryTheory.Functor.map_id]
    rfl
  exact (hinv _).symm.trans (congrArg ((sections.map (trivId ε).inv.hom).hom) key)

end Coordinates

section Prescribed

variable (ℓ : ℕ) [Fact ℓ.Prime] (Y : Scheme.{u}) (Ω : Type u) [Field Ω]
  [IsLocallyNoetherian Y] [CompactSpace Y] [IsRegular Y] [ConnectedSpace Y]

set_option maxHeartbeats 6000000 in
/-- A lisse sheaf with its monodromy written in a specified basis is isomorphic to a lisse
sheaf trivialized on the universal cover by the loop cocycle of those matrices. -/
theorem exists_trivialization_of_monodromyMatrices
    (t : Spec (.of (AlgebraicClosure Ω)) ⟶ Y)
    (F : LisseSheaf ℓ Y) {n : ℕ}
    (b : Module.Basis (Fin n) (PadicAlgCl ℓ) (LisseMonodromy.StalkSpace t F))
    (R : Aut (fiber t) →* Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))
    (hR : ∀ i j, Continuous fun g ↦ R g i j)
    (hb : ∀ g, LinearMap.toMatrix b b ((universalLisseMonodromy ℓ Y Ω).rep t F g) = R g) :
    let U := Scheme.universalCovers Y Ω
    ∃ (H : LisseSheaf ℓ Y), Nonempty (H ≅ F) ∧
      ∃ ε : (U.proj t)^*ᵃ[ℓ].obj H.obj ≅ ⨁ fun _ : Fin n ↦ unit ℓ (U.cover t),
        transitionMatrix ε (pullback.fst (U.proj t) (U.proj t))
          (pullback.snd (U.proj t) (U.proj t)) pullback.condition = loopMatrix (U := U) t R hR := by
  let U := Scheme.universalCovers Y Ω
  let hU (y : Spec (.of (AlgebraicClosure Ω)) ⟶ Y) (G : LisseSheaf ℓ Y) :=
    IsAdicLisseSheaf.exists_iso_upperStar_universalCover U y G.property
  have : WeaklyEtale (U.proj t) := U.weaklyEtale_proj t
  have : Surjective (U.proj t) := ⟨U.surjective_proj t⟩
  have : QuasiCompact (U.proj t) := U.quasiCompact_proj t
  obtain ⟨H₀, ε, hε⟩ := exists_iso_transitionMatrix_eq (U.proj t) (loopMatrix (U := U) t R hR)
    (loopMatrix_diagonal t R hR) (loopMatrix_cocycle t R hR)
  have hH : IsAdicLisseSheaf H₀ := ⟨Presieve.singleton (U.proj t),
    Scheme.Hom.singleton_mem_propQCPrecoverage (P := @WeaklyEtale) inferInstance,
    fun V f hf ↦ by cases hf; exact ⟨n, ⟨ε⟩⟩⟩
  let H : LisseSheaf ℓ Y := ⟨H₀, hH⟩
  let eH := LinearEquiv.ofBijective (coverStalkCoordinates t H ε)
    (bijective_coverStalkCoordinates t H ε hU)
  let e := eH.symm.trans b.equivFun.symm
  let M := universalLisseMonodromy ℓ Y Ω
  have he (g : Aut (fiber t)) (v : LisseMonodromy.StalkSpace t H) :
      e (M.rep t H g v) = M.rep t F g (e v) := by
    obtain ⟨x, rfl⟩ := eH.surjective v
    have hx : M.rep t H g (eH x) = eH (R g *ᵥ x) :=
      coverStalkCoordinates_intertwines t H ε hU R hR hε g x
    rw [hx]
    apply b.equivFun.injective
    simp only [e, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
      LinearEquiv.apply_symm_apply]
    rw [← hb g]
    simpa only [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply] using
      LinearMap.toMatrix_mulVec_repr b b (M.rep t F g) (b.equivFun.symm x)
  have hM := universalLisseMonodromy_isEquivalenceAt ℓ Y Ω t
  obtain ⟨f, hf⟩ := hM.full e.toLinearMap he
  have hbij : Function.Bijective ((WeilCoefficients.toModuleCat ℓ).map
      ((lisseStalk ℓ t).map f)).hom := by rw [hf]; exact e.bijective
  have : IsIso f := hM.isIso_of_bijective f hbij
  exact ⟨H, ⟨asIso f⟩, ε, hε⟩

end Prescribed

end Langlands.AlgebraicGeometry
