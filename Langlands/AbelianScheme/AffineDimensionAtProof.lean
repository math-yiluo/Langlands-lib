import Langlands.AbelianScheme.AffineDimensionAt
import Langlands.AbelianScheme.GeometricChevalleyProof
import Langlands.AbelianScheme.GeometricChevalleyInvarianceProof
import Langlands.GroupScheme.CommutativeSubquotients
import Langlands.GroupScheme.KernelSquareTransport
import Langlands.GroupScheme.RelativeIdentityComponent.SmoothBaseChangeProof
import Langlands.GroupScheme.RelativeIdentityComponent.SmoothExistenceProof
import Langlands.GroupScheme.RelativeLevi.GeometricFiberComparison
import Langlands.GroupScheme.SmoothFieldComponent

/-! # The affine dimension of the neutral geometric fibre -/

universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits hiding kernel

namespace Langlands.AbelianScheme

open GroupScheme

/-- Precomposing the quotient by an isomorphism identifies the two kernels. -/
theorem HasAffineDimension.of_iso {k : Type u} [Field k] [IsAlgClosed k]
    {G H : CommGroupScheme (Spec (CommRingCat.of k))} {δ : ℕ}
    (h : HasAffineDimension H δ) (e : G.toGrp ≅ H.toGrp) : HasAffineDimension G δ := by
  obtain ⟨A, q, hq, hd⟩ := h
  let f := CommGroupScheme.groupHom q
  let r : G ⟶ A.toCommGroupScheme := Additive.ofMul (e.hom ≫ f)
  let i := kernelSquareIso (e.hom ≫ f) f e (Iso.refl _) (Category.comp_id _).symm
  let j : (CommGroupScheme.kernel r).X ≅ (CommGroupScheme.kernel q).X :=
    (Grp.forget _).mapIso i
  have : IsIso e.hom.hom.hom.left := (Over.forget _).map_isIso ((Grp.forget _).map e.hom)
  have : Smooth f.hom.hom.left := hq.1
  have : Surjective f.hom.hom.left := hq.2.1
  have : IsAffineHom (CommGroupScheme.kernel q).X.hom := hq.2.2.2.1
  have : IsIso j.hom.left := (Over.forget _).map_isIso j.hom
  have hd' : SmoothOfRelativeDimension δ (CommGroupScheme.kernel r).X.hom :=
    GeometricChevalley.dimension_iso i hd
  refine ⟨A, r, ⟨?_, ?_, SmoothOfRelativeDimension.smooth δ _, ?_, ?_⟩, hd'⟩
  · exact inferInstanceAs (Smooth (e.hom.hom.hom.left ≫ f.hom.hom.left))
  · exact inferInstanceAs (Surjective (e.hom.hom.hom.left ≫ f.hom.hom.left))
  · rw [← j.hom.w]
    infer_instance
  · exact (Scheme.homeoOfIso ((Over.forget _).mapIso j)).connectedSpace_iff.2 hq.2.2.2.2

variable {S : Scheme.{u}} {P H : CommGroupScheme S} {i : H ⟶ P}

/-- Compare two relative components before passing to the geometric fibre. -/
theorem hasAffineDimensionAt_iff_of_component
    (hi : IsRelativeIdentityComponent P.toGrp (CommGroupScheme.groupHom i))
    (s : S) (δ : ℕ) : HasAffineDimensionAt P s δ ↔
      HasAffineDimension ((CommGroupScheme.baseChange (geometricPoint S s)).obj H) δ := by
  refine ⟨?_, fun h => ⟨H, i, hi, h⟩⟩
  rintro ⟨H', i', hi', h⟩
  exact h.of_iso ((GroupScheme.baseChange (geometricPoint S s)).mapIso (hi.iso hi'))

/-- Choose a relative component and use the dimension formula on its fibres. -/
private theorem exists_bounded {d : ℕ} (hd : SmoothOfRelativeDimension d P.X.hom) (s : S) :
    (∃! δ : ℕ, HasAffineDimensionAt P s δ) ∧
      ∀ δ : ℕ, HasAffineDimensionAt P s δ → δ ≤ d := by
  obtain ⟨J, j, hj, _, hc⟩ := RelativeIdentityComponent.smoothExistence S P.toGrp
    (SmoothOfRelativeDimension.smooth d P.X.hom)
  have : IsOpenImmersion j.hom.hom.left := hj.isOpenImmersion
  have : Mono j.hom.hom := Over.mono_of_mono_left _
  have : IsCommMonObj J.X := isCommMonObj_of_mono j
  let H : CommGroupScheme S := { toGrp := J }
  let i : H ⟶ P := Additive.ofMul j
  have hi : IsRelativeIdentityComponent P.toGrp (CommGroupScheme.groupHom i) := hj
  have : SmoothOfRelativeDimension d J.X.hom := by
    rw [← Over.w j.hom.hom]
    simpa using (inferInstance : SmoothOfRelativeDimension (0 + d) (j.hom.hom.left ≫ P.X.hom))
  let G := (CommGroupScheme.baseChange (geometricPoint S s)).obj H
  have hG : SmoothOfRelativeDimension d G.X.hom :=
    inferInstanceAs (SmoothOfRelativeDimension d (pullback.snd J.X.hom (geometricPoint S s)))
  have : Smooth G.X.hom := SmoothOfRelativeDimension.smooth d _
  have hconn : ConnectedSpace G.X.left :=
    pullback_of_geometrically (GeometricallyConnected.geometrically_connectedSpace (f := J.X.hom))
      _ (geometricPoint S s)
  obtain ⟨⟨_, A, q, hq, _⟩, hdim⟩ := chevalleyDimensionFormula _ G d hG
    (quasiCompact_of_smooth_connected G.toGrp) hconn
  obtain ⟨δ, a, _, hker, _, hsum⟩ := hdim A q hq
  have hδ : HasAffineDimension G δ := ⟨A, q, hq, hker⟩
  have hiff := hasAffineDimensionAt_iff_of_component hi s
  have uniq (ε : ℕ) (hε : HasAffineDimensionAt P s ε) : ε = δ :=
    (chevalleyQuotientUniqueness _ G).2 ε δ ((hiff ε).mp hε) hδ
  refine ⟨⟨δ, (hiff δ).mpr hδ, uniq⟩, ?_⟩
  intro ε hε
  rw [uniq ε hε, hsum]
  exact Nat.le_add_right δ a

/-- Pull the relative component back, then compare the two geometric points. -/
theorem HasAffineDimensionAt.baseChange {T : Scheme.{u}} (b : T ⟶ S) (t : T)
    (hs : Smooth P.X.hom) {δ : ℕ} (h : HasAffineDimensionAt P (b t) δ) :
    HasAffineDimensionAt ((CommGroupScheme.baseChange b).obj P) t δ := by
  obtain ⟨H, i, hi, hδ⟩ := h
  refine ⟨(CommGroupScheme.baseChange b).obj H, (CommGroupScheme.baseChange b).map i,
    RelativeIdentityComponent.smoothBaseChange S P.toGrp hs H.toGrp
      (CommGroupScheme.groupHom i) hi T b, ?_⟩
  have h' := (chevalleyQuotientBaseChange _ _ (RelativeLevi.geometricPointMap b t)
    ((CommGroupScheme.baseChange (geometricPoint S (b t))).obj H)).2 δ hδ
  exact h'.of_iso (((RelativeLevi.geometricFiberBaseChangeIso b t).app H.toGrp).symm)

/-- The affine dimension is unique, bounded by the relative dimension,
independent of the chosen component and preserved by arbitrary base change. -/
theorem affineDimensionAt : AffineDimensionAtStatement.{u} := by
  intro S P d hd
  refine ⟨fun s => (exists_bounded hd s).1, fun s => (exists_bounded hd s).2,
    fun _ _ hi => hasAffineDimensionAt_iff_of_component hi, ?_⟩
  intro T b t δ
  have hs := SmoothOfRelativeDimension.smooth d P.X.hom
  refine ⟨fun h => ?_, fun h => h.baseChange b t hs⟩
  obtain ⟨ε, hε, _⟩ := (exists_bounded hd (b t)).1
  have ht : SmoothOfRelativeDimension d ((CommGroupScheme.baseChange b).obj P).X.hom :=
    inferInstanceAs (SmoothOfRelativeDimension d (pullback.snd P.X.hom b))
  have heq := (exists_bounded ht t).1.unique h (hε.baseChange b t hs)
  exact heq.symm ▸ hε

end Langlands.AbelianScheme
