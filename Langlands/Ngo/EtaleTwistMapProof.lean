import Langlands.Ngo.EtaleTwistMap

/-! # Gluing an equivariant morphism in étale frames -/

open CategoryTheory AlgebraicGeometry Opposite

namespace Langlands.Ngo

universe u v

/-- The formula in a frame is independent of the section, even on disconnected tests. -/
theorem TwistedSpace.mapInFrame_eq {X : Scheme.{u}} {D : Type v} [Group D]
    {ρ : EtaleRightTorsor X D} {Y Z : Over X} {a : D →* Aut Y} {b : D →* Aut Z}
    (B : TwistedSpace ρ a) (C : TwistedSpace ρ b) (p : Y ⟶ Z)
    (h : ∀ d, (a d).asIso.hom ≫ p = p ≫ (b d).asIso.hom)
    {T : Over X} (s t : ρ.F.obj (op T)) (x : T ⟶ B.bundle) :
    B.mapInFrame C p s x = B.mapInFrame C p t x := by
  obtain ⟨d, rfl, _⟩ := ρ.simply_transitive t s
  ext1
  apply Scheme.hom_ext_of_forall
  intro z
  let U : T.left.Opens := ⟨{w | d w = d z}, d.isLocallyConstant.isOpen_fiber (d z)⟩
  refine ⟨U, show d z = d z from rfl, ?_⟩
  let i : Over.mk (U.ι ≫ T.hom) ⟶ T := Over.homMk U.ι rfl
  have hd : d.comap i.left.base.hom = LocallyConstant.const U.toScheme (d z) := by
    ext w
    exact w.property
  have he : i ≫ B.mapInFrame C p (ρ.act t d) x = i ≫ B.mapInFrame C p t x := by
    rw [← TwistedSpace.mapInFrame_natural, ← TwistedSpace.mapInFrame_natural,
      ρ.restrict_act, hd]
    exact TwistedSpace.mapInFrame_change p h (ρ.F.map i.op t) (d z) (i ≫ x)
  exact congrArg CommaMorphism.left he

/-- Equivariant morphisms descend uniquely between the given twists. -/
theorem twistMap : TwistMapStatement.{u,v} := by
  intro X D _ ρ Y Z a b B C p h
  -- The arrows to the source whose domains admit a frame form a covering sieve.
  let S : Sieve B.bundle :=
    { arrows := fun T _ => Nonempty (ρ.F.obj (op T))
      downward_closed := by
        intro T U f hf g
        exact hf.map (ρ.F.map g.op) }
  have hS : S ∈ (Scheme.etaleTopology.over X) B.bundle := by
    obtain ⟨𝒰, h𝒰⟩ := (ρ.pullback B.bundle.hom).locally_nonempty
    rw [GrothendieckTopology.mem_over_iff]
    apply (Scheme.mem_grothendieckTopology_iff (P := @Etale)).mpr
    refine ⟨𝒰, ?_⟩
    rintro _ _ ⟨i⟩
    exact (Sieve.overEquiv_iff S (𝒰.f i)).mpr (h𝒰 i)
  -- The value on each arrow can be computed in any frame on its domain.
  let m : Presieve.FamilyOfElements (yoneda.obj C.bundle) S.arrows :=
    fun _ x hx => B.mapInFrame C p (Classical.choice hx) x
  have value {T : Over X} (x : T ⟶ B.bundle) (hx : S x) (s : ρ.F.obj (op T)) :
      m x hx = B.mapInFrame C p s x :=
    B.mapInFrame_eq C p h (Classical.choice hx) s x
  have hm : m.Compatible := by
    apply (Presieve.compatible_iff_sieveCompatible _).mpr
    intro T U x f hx
    let s : ρ.F.obj (op T) := Classical.choice hx
    rw [value _ _ (ρ.F.map f.op s), value x hx s]
    exact TwistedSpace.mapInFrame_natural p f s x
  let : Scheme.etaleTopology.{u}.Subcanonical :=
    .of_le Scheme.etaleTopology_le_proetaleTopology
  obtain ⟨q, hq, hu⟩ := GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable
    (yoneda.obj C.bundle) S hS m hm
  refine ⟨q, ?_, fun q' hq' => hu q' ?_⟩
  · intro T s y
    have e := hq (B.chart s y) (show S (B.chart s y) from ⟨s⟩)
    rw [value _ _ s, TwistedSpace.mapInFrame, Equiv.symm_apply_apply] at e
    exact e
  · intro T x hx
    let s : ρ.F.obj (op T) := Classical.choice hx
    rw [value _ _ s]
    change x ≫ q' = C.chart s ((B.chart s).symm x ≫ p)
    simpa only [Equiv.apply_symm_apply] using hq' s ((B.chart s).symm x)

end Langlands.Ngo
