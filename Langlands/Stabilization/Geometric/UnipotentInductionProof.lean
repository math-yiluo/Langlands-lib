import Langlands.Stabilization.Geometric.UnipotentInduction
import Langlands.Stabilization.Geometric.UnipotentProductSupportProof
import Langlands.Stabilization.Geometric.Descent.UnipotentOrbit

noncomputable section

open CategoryTheory Langlands.GroupScheme Langlands.Global
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric

section Field

variable {k : Type u} [Field k] [CharZero k] {M G : MultipleGroup k}
  {W : CentralTorus M} {Z : CentralTorus G} {l : LeviEmbedding M G}

/-- At one place, the embedded torus can be detected after the Levi
embedding and geometric conjugacy into another ambient component. -/
theorem LeviEmbedding.RespectsCenter.mem_range_iff
    {a : W.Z.toGrp ≅ Z.Z.toGrp} (ha : l.RespectsCenter Z W a)
    {i : M.Index} {j : G.Index} {x : (M.component i).points} {y : (G.component j).points}
    (h : G.GeometricallyConjugate (i := l.index i) (j := j) (l.toComponentMap.onPoints i x) y) :
    x ∈ (rationalPoints.map (W.embed i)).range ↔ y ∈ (rationalPoints.map (Z.embed j)).range := by
  have hi : IsClosedSubgroup (l.map i) := by
    obtain ⟨_, p, m, hp, hm, he⟩ := l.levi i
    rw [← he]
    exact hm.isClosedSubgroup.comp hp.isClosedSubgroup
  let : Mono (l.map i).hom.hom := hi.mono_overHom
  have hs (z : rationalPoints W.Z.toGrp) :
      l.toComponentMap.onPoints i (rationalPoints.map (W.embed i) z) =
        rationalPoints.map (Z.embed (l.index i)) (rationalPoints.map a.hom z) := by
    simp only [ComponentMap.onPoints, rationalPoints.map_apply, Category.assoc,
      ← Grp.comp_hom_hom, ha i]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨rationalPoints.map a.hom z, ((h.eq_embed_iff Z _).mp ?_).symm⟩
    rw [← hs, hz]
  · rintro ⟨z, hz⟩
    refine ⟨rationalPoints.map a.inv z, ?_⟩
    apply (cancel_mono (l.map i).hom.hom).mp
    change l.toComponentMap.onPoints i _ = l.toComponentMap.onPoints i x
    have hinv : rationalPoints.map a.hom (rationalPoints.map a.inv z) = z := by
      simp only [rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom, Iso.inv_hom_id,
        Grp.id_hom_hom, Category.comp_id]
    rw [hs, hinv]
    exact ((h.eq_embed_iff Z z).mpr hz.symm).symm

end Field

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
  {Z : GlobalCentralTorus G} {A : CoefficientCase.{u,v,w,r} F}

open GlobalCentralTorus

theorem GlobalCentralTorus.Character.existsUnique_unipotentPart (ζ : Z.Character)
    (S : Finset (Place F)) : ∃! p, ζ.IsUnipotentPart S p := by
  let j := G.indices S (Classical.choice G.nonempty)
  have h : Z.orbit (Z.domain S) j 1 ∈ ζ.semisimpleClasses (Z.domain S) := by
    refine ⟨j, 1, rfl, ?_, ?_⟩
    · intro v
      have hu : ((G.localGroup v.val).component (j v)).Unipotent 1 := by
        intro n ρ
        rw [map_one, Matrix.GeneralLinearGroup.coe_one, sub_self]
        exact ⟨1, pow_one _⟩
      exact hu.hasSemisimplePart_one.1
    · rintro z ⟨g, hg⟩
      have hz : z = 1 := Z.embedAt_injective S j (by simpa using hg)
      rw [hz, map_one]
  let c : ζ.SS S := ⟨_, h⟩
  have hc : Z.IsIdentityClass (Z.domain S) c.val := ⟨j, rfl⟩
  let p : ζ.Part S := ⟨ζ.stablePart S c, c, rfl⟩
  have hp : ζ.IsUnipotentPart S p := ⟨c, Character.mem_stablePart_of_identity hc hc, hc⟩
  exact ⟨p, hp, fun _ hq => hq.unique hp⟩

private theorem embed_range_iff {S : Finset (Place F)} (Z : GlobalCentralTorus G)
    (p : G.Points S) : p.2 ∈ (Z.embedAt S p.1).range ↔
      ∀ v : S, p.2 v ∈ (rationalPoints.map ((Z.localTorus v.val).embed (p.1 v))).range := by
  constructor
  · rintro ⟨z, hz⟩ v
    exact ⟨z v, congrFun hz v⟩
  · intro hv
    choose z hz using hv
    exact ⟨z, funext hz⟩

theorem LeviInduction.MatchesParts.unipotent_iff {I : LeviInduction A}
    {p : I.M.ζ.Part I.M.V} {q : A.ζ.Part A.V} (h : I.MatchesParts p q) :
    I.M.ζ.IsUnipotentPart I.M.V p ↔ A.ζ.IsUnipotentPart A.V q := by
  obtain ⟨c, hc, d, hd, x, y, hx, hy, hrel⟩ := h
  rw [Character.isUnipotentPart_iff hc, Character.isUnipotentPart_iff hd,
    isIdentityClass_iff_mem_range hx, isIdentityClass_iff_mem_range hy,
    embed_range_iff, embed_range_iff]
  constructor
  · intro h w
    let v : I.M.V := ⟨w.val, I.places.symm ▸ w.property⟩
    exact ((I.center.localRespects v.val).mem_range_iff (hrel v)).mp (h v)
  · intro h v
    let w : A.V := ⟨v.val, I.places ▸ v.property⟩
    exact ((I.center.localRespects v.val).mem_range_iff (hrel v)).mpr (h w)

theorem unipotentInduction : UnipotentInductionStatement.{u,v,w,r} := by
  intro F _ _ A
  refine ⟨A.ζ.existsUnique_unipotentPart _, fun _ _ _ h => h.unipotent_iff, ?_⟩
  intro _ S L X hX hsub hs p hp
  have hm (i : L.Index) (e : (L.levi i).M.D.Γ) (q : A.ζ.Part A.V)
      (h : (L.levi i).indΓ e q ≠ 0) : e ∈ (L.levi i).M.D.Γunip ↔ A.ζ.IsUnipotentPart A.V q :=
    ((L.levi i).M.D.mem_Γunip_iff_part e).trans ((hs i e q h).unipotent_iff)
  constructor
  · obtain ⟨q, hq⟩ := (A.ζ.existsUnique_unipotentPart S).exists
    choose a ha using fun i => ((L.levi i).M.ζ.existsUnique_unipotentPart S).exists
    refine ⟨q, a, hq, ha, ?_, ?_, fun i e h => (hm i e p h).mpr hp⟩
    · exact (unipotentProductSupport.{u,v,w,r,0} X.full).2.2.2 hX
    · exact fun i => (unipotentProductSupport.{u,v,w,r,0} (X.sub i)).2.2.2 (hsub i)
  · intro i e he q hq
    by_contra h
    exact hq (((hm i e q h).mp he).unique hp)

end Langlands.Stabilization.Geometric
