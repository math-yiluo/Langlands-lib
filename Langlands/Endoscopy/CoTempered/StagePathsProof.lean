import Langlands.Endoscopy.CoTempered.StagePaths

/-! # Recovering paths from induction in stages: proof -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet PacketCoordinates
open scoped TensorProduct Classical

universe u v w i g r o k n m a

section Separation
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {F : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}

/-- Intertwiners between the chosen models of distinct admissible irreducible
classes vanish. -/
private theorem model_map_zero {L : LocalGroup.{g}} {c d : LocalGroup.Irr.{g,r} L}
    (hne : c ≠ d) (f : (L.model c).representation.IntertwiningMap (L.model d).representation) :
    f = 0 := by
  obtain ⟨hc, ec⟩ := c.val.exists_eq.choose_spec
  obtain ⟨hd, ed⟩ := d.val.exists_eq.choose_spec
  have : (L.model c).representation.IsIrreducible := hc
  have : (L.model d).representation.IsIrreducible := hd
  refine (Representation.IsIrreducible.bijective_or_eq_zero f).resolve_left fun hf => hne ?_
  exact Subtype.ext (ec.symm.trans
    ((SmoothRep.irreducibleIsoClass_eq_of_equiv hc hd (f.ofBijective hf)).trans ed))

/-- Multiplicity-freeness of the packet at `x` makes the stage built by
`LiftData.stage` separated. -/
theorem stage_separated (R : F.Operators) {x : Key K} (p : B.Presentation x)
    (A : PacketCoordinates B) (L : A.Row p.residual) (M : A.Row x) (T : Action R p)
    (J : LiftData L M T) (H : BlockData A p) (N : p.Counts) (S : R.Splitting p N)
    (hm : (B.packet x).MultiplicityFree) : (J.stage N H S).Separated := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b h
    exact hm (congrArg Subtype.val h)
  · intro c d hne f
    exact model_map_zero (fun h => hne (Subtype.ext h)) f
  · intro d
    exact ⟨fun b => (S ((B.packet p.residual).toSupport d)).proj b,
      (S ((B.packet p.residual).toSupport d)).total⟩

end Separation

section Projections
variable {G : Type*} [Group G] {V X : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup X] [Module ℂ X] {ρ : Representation ℂ G V} {σ : Representation ℂ G X}
    {ι : Type*} [Fintype ι] {U : ι → Type*} [∀ b, AddCommGroup (U b)] [∀ b, Module ℂ (U b)]
    {τ : ∀ b, Representation ℂ G (U b)}
    (emb : ∀ b, (τ b).IntertwiningMap ρ) (π : ∀ b, ρ.IntertwiningMap (τ b))
    (hπ : ∀ f, ∑ b, emb b (π b f) = f)

include hπ

/-- An injective intertwiner from an irreducible representation has a nonzero
projection to one of the summands, among those allowed to be nonzero. -/
private theorem exists_projection_ne_zero [σ.IsIrreducible] (K : σ.IntertwiningMap ρ)
    (hK : Function.Injective K) (P : ι → Prop) (hzero : ∀ b, ¬ P b → (π b).comp K = 0) :
    ∃ b, P b ∧ (π b).comp K ≠ 0 := by
  by_contra hno
  push Not at hno
  have : Nontrivial X := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) σ.asModule
  obtain ⟨y₀, hy₀⟩ := exists_ne (0 : X)
  apply hy₀
  apply hK
  rw [map_zero, ← hπ (K y₀)]
  refine Finset.sum_eq_zero fun b _ => ?_
  have hb : (π b).comp K = 0 := by
    by_cases h : P b
    · exact hno b h
    · exact hzero b h
  have h := DFunLike.congr_fun hb y₀
  change π b (K y₀) = 0 at h
  rw [h, map_zero]

/-- If exactly one projection of an intertwiner from an irreducible representation
survives, the inclusion of that irreducible summand factors through it. -/
private theorem factors_of_unique (K : σ.IntertwiningMap ρ) (b : ι) [(τ b).IsIrreducible]
    [σ.IsIrreducible] (hb : (π b).comp K ≠ 0) (hzero : ∀ b', b' ≠ b → (π b').comp K = 0)
    (v : U b) : ∃ w, emb b v = K w := by
  have hsum : ∀ z, K z = emb b (π b (K z)) := by
    intro z
    conv_lhs => rw [← hπ (K z)]
    refine Finset.sum_eq_single b (fun b' _ hb' => ?_) (by simp)
    have h := DFunLike.congr_fun (hzero b' hb') z
    change π b' (K z) = 0 at h
    rw [h, map_zero]
  have hbij : Function.Bijective ((π b).comp K) :=
    (Representation.IsIrreducible.bijective_or_eq_zero _).resolve_right hb
  obtain ⟨w, hw⟩ := hbij.2 v
  refine ⟨w, ?_⟩
  change π b (K w) = v at hw
  rw [hsum w, hw]

end Projections

section Paths
variable {E : Blocks.{u,v,w}} {S M T : Level.{u,v,w,i,g,r,o,m} E} {t : ℕ}
    {D : Presentation.{u,v,w,i,g,r,o,k,n,m} S T (t+1)}
    {I : Presentation.{u,v,w,i,g,r,o,k,n,m} S M t}
    {O : Presentation.{u,v,w,i,g,r,o,k,n,m} M T 1}

/-- Let `K` be an injective intertwiner into the direct induction over `d`, from the
model of the label of a final occurrence `z`. Under the separation hypotheses `z`
is matched with a direct summand over `d`, and the inclusion of that summand
factors through `K`. -/
private theorem matched_summand (hmf : T.packet.MultiplicityFree)
    (hsep : ∀ x y : T.Irr, x ≠ y → ∀ f : (T.model x).representation.IntertwiningMap
      (T.model y).representation, f = 0)
    (d : S.packet.Occ)
    (hproj : ∃ π : ∀ b, (D.ind (S.packet.label d)).act.IntertwiningMap
        (T.model (D.data.label (S.packet.label d) b)).representation,
      ∀ f, ∑ b, D.emb (S.packet.label d) b (π b f) = f)
    (z : T.packet.Occ) (l : T.Irr) (hz : T.packet.label z = l)
    (K : (T.model l).representation.IntertwiningMap (D.ind (S.packet.label d)).act)
    (hK : Function.Injective K) :
    ∃ b : D.data.Summand (S.packet.label d), D.data.matchOcc ⟨d, b⟩ = z ∧
      ∀ v, ∃ w, D.emb (S.packet.label d) b v = K w := by
  obtain ⟨π, hπ⟩ := hproj
  have : (T.model l).representation.IsIrreducible := T.simple _
  -- A summand whose matched occurrence is not `z` has a different label.
  have hzero : ∀ b, ¬ D.data.matchOcc ⟨d, b⟩ = z → (π b).comp K = 0 := by
    intro b hb
    refine hsep _ _ (fun hl => hb (hmf ?_)) _
    rw [D.data.preserves, hz]
    exact hl.symm
  obtain ⟨b, he, hb⟩ := exists_projection_ne_zero (D.emb (S.packet.label d)) π hπ K hK _ hzero
  have : (T.model (D.data.label (S.packet.label d) b)).representation.IsIrreducible :=
    T.simple _
  refine ⟨b, he, factors_of_unique (D.emb (S.packet.label d)) π hπ K b hb fun b' hb' => ?_⟩
  refine hzero b' fun h => hb' ?_
  exact eq_of_heq (Sigma.mk.inj (D.data.matchOcc.injective (h.trans he.symm))).2

/-- Every direct occurrence is reached by a path through an inner and an outer
occurrence, and its inclusion factors through the staged inclusion. -/
private theorem nonempty_through (hD : D.Separated) (G : StageMaps D I O) (j : D.data.Occ) :
    Nonempty (Through D I O G.gl G.view j) := by
  obtain ⟨⟨q, o⟩, hq⟩ := O.data.matchOcc.surjective (D.data.matchOcc j)
  obtain ⟨j', rfl⟩ := I.data.matchOcc.surjective q
  obtain ⟨b, hb, hf⟩ := matched_summand hD.1 hD.2.1 j'.1 (hD.2.2 j'.1)
    (O.data.matchOcc ⟨I.data.matchOcc j', o⟩) _ (O.data.preserves _)
    ((G.outer j').incl.comp (O.emb _ o)) ((G.outer j').injective.comp (O.injective _ o))
  obtain rfl : (⟨j'.1, b⟩ : D.data.Occ) = j := D.data.matchOcc.injective (hb.trans hq)
  exact ⟨{ path := ⟨j'.2, o, hq⟩
           value := (G.outer j').value
           incl := (G.outer j').incl
           injective := (G.outer j').injective
           values := (G.outer j').values
           factors := hf
           last := (G.outer j').last }⟩

/-- Separation of the direct presentation, restriction for the outer one and the
stage maps give the stages. -/
theorem stages_of_stageMaps (hD : D.Separated) (hO : O.Restriction) (G : StageMaps D I O) :
    Nonempty (Stages D I O) :=
  ⟨{ keep := G.keep
     last := G.last
     gl := G.gl
     view := G.view
     faithful := G.faithful
     descend := G.descend
     through := fun j => (nonempty_through hD G j).some
     restrict := hO }⟩

end Paths

theorem stagePaths : StagePathsStatement.{u,v,w,i,g,r,o,k,n,m,a} :=
  ⟨fun R _ p A L M T J H N S hm => stage_separated R p A L M T J H N S hm,
    fun _ _ _ hD hO G => stages_of_stageMaps hD hO G⟩

end Langlands.Endoscopy.CoTempered
