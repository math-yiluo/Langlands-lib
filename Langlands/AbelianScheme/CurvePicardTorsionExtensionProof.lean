import Langlands.AbelianScheme.CurvePicardTorsionExtensionStatement
import WeilConjectures.AlgebraicGeometry.Picard.Jacobian
import WeilConjectures.AlgebraicGeometry.AbelianVariety.GeometricPoints
import WeilConjectures.AlgebraicGeometry.DensePoints
import WeilConjectures.AlgebraicGeometry.Curve.PicProperNTorsionTorsion
import WeilConjectures.AlgebraicGeometry.Morphisms.FiberDegree
import WeilConjectures.AlgebraicGeometry.AbelianVariety.Torsion

/-! # Rational points and full torsion of the Picard group after a finite separable extension:
proof

This module proves `Langlands.AbelianScheme.CurvePicardTorsionExtensionStatement` (the Stacks
Project, *Algebraic Curves*, Lemma 17.2, tag 0CDU, for every genus). Let `C` be a smooth proper
geometrically connected curve of genus `g` over a field `K` and `n` prime to the characteristic.

* `J₀`, the Jacobian of `C` over `K`, represents `Pic^0_{C/K}` compatibly with the group laws
  and is an abelian variety of dimension `g`; its `n`-torsion `J₀[n]` is finite étale over `K`.
* A closed point of `C` with finite separable residue field and the finitely many points of
  `J₀[n]` with values in an algebraic closure `Ω` of `K` are all defined over one finite
  separable extension `L ⊆ Ω` (`exists_intermediateField_forall_algHom_mem`).
* Since `C_L` has an `L`-rational point, `Pic^0_{C/K}(L)` is the group of degree-zero classes of
  `Pic(C_L)` (`bijective_toSheafify_tensorUnit`, `bijective_toSheafify_overMap`), and
  `(ℤ/nℤ)^{2g} ≅ J₀(Ω)[n] = J₀(L)[n] ⊆ J₀(L) ≅ Pic^0(C_L) ⊆ Pic(C_L)`.
-/

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory CategoryTheory.MonObj
  AlgebraicGeometry AlgebraicGeometry.Scheme

namespace Langlands.AbelianScheme.CurvePicardTorsionExtension

section Algebra

/-- Let `R` be a finite étale algebra over a field `K`, let `Ω` be a field extension of `K` and
let `L₀ ⊆ Ω` be a finite separable intermediate field. Then there is a finite separable
intermediate field `L₀ ⊆ L ⊆ Ω` containing the image of every `K`-algebra map `R → Ω`. -/
theorem exists_intermediateField_forall_algHom_mem {K Ω R : Type u} [Field K] [Field Ω]
    [Algebra K Ω] [CommRing R] [Algebra K R] [Algebra.Etale K R] [Module.Finite K R]
    (L₀ : IntermediateField K Ω) [FiniteDimensional K L₀] [Algebra.IsSeparable K L₀] :
    ∃ L : IntermediateField K Ω, L₀ ≤ L ∧ FiniteDimensional K L ∧ Algebra.IsSeparable K L ∧
      ∀ (φ : R →ₐ[K] Ω) (r : R), φ r ∈ L := by
  let b := Module.Free.chooseBasis K R
  let S : Set Ω := Set.range fun q : (R →ₐ[K] Ω) × Module.Free.ChooseBasisIndex K R ↦ q.1 (b q.2)
  have hsep (φ : R →ₐ[K] Ω) (r : R) : IsSeparable K (φ r) := by
    have : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
    have h := Algebra.IsSeparable.isSeparable K (Ideal.Quotient.mk (RingHom.ker φ) r)
    have h' := h.map (Ideal.kerLiftAlg φ) (Ideal.kerLiftAlg_injective φ)
    rwa [Ideal.kerLiftAlg_mk] at h'
  have : FiniteDimensional K (IntermediateField.adjoin K S) :=
    IntermediateField.finiteDimensional_adjoin (by
      rintro _ ⟨q, rfl⟩
      exact (Algebra.IsIntegral.isIntegral (b q.2)).map q.1)
  have : Algebra.IsSeparable K (IntermediateField.adjoin K S) :=
    (IntermediateField.isSeparable_adjoin_iff_isSeparable K Ω).2 (by
      rintro _ ⟨q, rfl⟩
      exact hsep q.1 (b q.2))
  refine ⟨L₀ ⊔ IntermediateField.adjoin K S, le_sup_left, inferInstance, inferInstance,
    fun φ r ↦ ?_⟩
  have hle : (⊤ : Submodule K R) ≤ (L₀ ⊔ IntermediateField.adjoin K S).toSubalgebra.toSubmodule.comap
      φ.toLinearMap := by
    rw [← b.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (le_sup_right : IntermediateField.adjoin K S ≤ L₀ ⊔ IntermediateField.adjoin K S)
      (IntermediateField.subset_adjoin K S ⟨(φ, i), rfl⟩)
  exact hle Submodule.mem_top

end Algebra

section PicardZero

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
  [GeometricallyIntegral (X ↘ Spec (.of k))]

/-- For a smooth proper geometrically integral curve `X` over a field `k` with a `k`-rational
point, the sheafification map from the classes of fibrewise degree zero on `X ×_k k` to
`Pic^0_{X/k}(k)` is bijective. -/
theorem bijective_toSheafify_tensorUnit (σ : Spec (.of k) ⟶ X)
    (hσ : σ ≫ (X ↘ Spec (.of k)) = 𝟙 _) :
    Function.Bijective ((toSheafify (Scheme.fppfTopology.over (Spec (.of k)))
      (picardSubfunctorDegree (X ↘ Spec (.of k)) 0).toFunctor).app
        (.op (𝟙_ (Over (Spec (.of k)))))) := by
  set f := X ↘ Spec (.of k)
  let T₀ := 𝟙_ (Over (Spec (.of k)))
  let J := Scheme.fppfTopology.over (Spec (.of k))
  let S := picardSubfunctorDegree f 0
  let α : S.toFunctor ⟶ (picardFunctor f).obj := S.ι ≫ toPicardFunctor f
  let β : picardFunctorDegree f 0 ⟶ picardFunctor f :=
    ⟨sheafifyLift J α (picardFunctor f).property⟩
  have fac : toSheafify J S.toFunctor ≫ β.hom = α := toSheafify_sheafifyLift J α _
  have : Presheaf.IsLocallyInjective J α := inferInstance
  have : Presheaf.IsLocallyInjective J β.hom :=
    Presheaf.isLocallyInjective_of_isLocallyInjective_of_isLocallySurjective_fac J α fac
  have hβ : Function.Injective (β.hom.app (.op T₀)) :=
    (Sheaf.isLocallyInjective_iff_injective β).1 this _
  have hβS {T : Over (Spec (.of k))} (M : S.toFunctor.obj (.op T)) :
      β.hom.app _ ((toSheafify J S.toFunctor).app _ M) = (toPicardFunctor f).app _ M.1 :=
    ConcreteCategory.congr_hom (NatTrans.congr_app fac (.op T)) M
  have hsplit := bijective_pic_split f σ hσ
    isIso_pushforwardUnitMap_pullback_snd_of_geometricallyIntegral T₀
  have hone (a : (Spec (.of k)).Pic) : a = 1 := by
    obtain ⟨e⟩ := Modules.IsInvertible.nonempty_iso_unit (X := Spec (.of k)) default
      ((fromSkeleton _).obj a.val)
    exact Pic.eq_iff_nonempty_iso.2 ⟨e ≪≫ Pic.oneIso.symm⟩
  refine ⟨fun M₁ M₂ h ↦ ?_, fun (s : (picardFunctorDegree f 0).obj.obj (.op T₀)) ↦ ?_⟩
  · have h' := congrArg (β.hom.app _) h
    rw [hβS, hβS] at h'
    exact Subtype.ext (hsplit.1 (Prod.ext (by
      change Pic.map _ _ = Pic.map _ _
      exact (hone _).trans (hone _).symm) h'))
  · have hdeg (t : T₀.left) : picardDegree f (β.hom.app _ s) t = 0 := by
      obtain ⟨Z, g, ⟨a, ha⟩, -, -, z, rfl⟩ := exists_flat_mem_of_mem_fppfTopology_over
        (Presheaf.imageSieve_mem J (toSheafify J S.toFunctor) s) t
      rw [← picardDegree_map, ← NatTrans.naturality_apply β.hom,
        show (picardFunctorDegree f 0).obj.map g.op s = (toSheafify J S.toFunctor).app _ a from
          ha.symm, hβS,
        picardDegree_toPicardFunctor]
      exact (mem_picardSubfunctorDegree_iff f 0 a.1).1 a.2 z
    obtain ⟨M, hM⟩ := hsplit.2 (1, β.hom.app _ s)
    have hM₂ : (toPicardFunctor f).app _ M = β.hom.app _ s := congrArg Prod.snd hM
    have hMS : M ∈ S.obj (.op T₀) := (mem_picardSubfunctorDegree_iff f 0 M).2 fun t ↦ by
      rw [← picardDegree_toPicardFunctor, hM₂]
      exact hdeg t
    exact ⟨⟨M, hMS⟩, hβ (by rw [hβS]; exact hM₂)⟩

end PicardZero

section BaseChange

variable {k : Type u} [Field k] {C : Scheme.{u}} [C.Over (Spec (.of k))]
  [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))] [IsProper (C ↘ Spec (.of k))]
  [GeometricallyIntegral (C ↘ Spec (.of k))]

/-- Let `C` be a smooth proper geometrically integral curve over `k` and `K/k` a field extension
such that `C_K = C ×_k K` has a `K`-rational point. Then the sheafification map from the classes
of fibrewise degree zero on `C ×_k K` to `Pic^0_{C/k}(K)` is bijective; here `Spec K` is viewed
as the `k`-scheme `(Over.map g).obj (𝟙_ _)`, `g : Spec K ⟶ Spec k`. -/
theorem bijective_toSheafify_overMap {K : Type u} [Field K] [Algebra k K]
    (σ : Spec (.of K) ⟶
      pullback (C ↘ Spec (.of k)) (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    (hσ : σ ≫ pullback.snd _ _ = 𝟙 _) :
    Function.Bijective ((toSheafify (Scheme.fppfTopology.over (Spec (.of k)))
      (picardSubfunctorDegree (C ↘ Spec (.of k)) 0).toFunctor).app
        (.op ((Over.map (Spec.map (CommRingCat.ofHom (algebraMap k K)))).obj
          (𝟙_ (Over (Spec (.of K))))))) := by
  let C' := pullback (C ↘ Spec (.of k)) (Spec.map (CommRingCat.ofHom (algebraMap k K)))
  let : C'.Over (Spec (.of K)) := ⟨pullback.snd _ _⟩
  have h : IsPullback (pullback.fst (C ↘ Spec (.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k K)))) (C' ↘ Spec (.of K))
      (C ↘ Spec (.of k)) (Spec.map (CommRingCat.ofHom (algebraMap k K))) :=
    IsPullback.of_hasPullback _ _
  have : SmoothOfRelativeDimension 1 (C' ↘ Spec (.of K)) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd _ _))
  have : IsProper (C' ↘ Spec (.of K)) := inferInstanceAs (IsProper (pullback.snd _ _))
  have : GeometricallyIntegral (C' ↘ Spec (.of K)) :=
    inferInstanceAs (GeometricallyIntegral (pullback.snd _ _))
  have hA := bijective_toSheafify_tensorUnit (X := C') σ hσ
  let E := picardFunctorDegreeIsoOfIsPullback _ h 0
  let ES := picardSubfunctorDegreeIsoOfIsPullback _ h 0
  have hfac := NatTrans.congr_app
    (whiskerLeft_toSheafify_picardFunctorDegreeIsoOfIsPullback_hom _ h 0)
    (.op (𝟙_ (Over (Spec (.of K)))))
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app] at hfac
  have hfac' := fun x ↦ ConcreteCategory.congr_hom hfac x
  simp only [ConcreteCategory.comp_apply] at hfac'
  have hE : Function.Bijective (E.hom.app (.op (𝟙_ (Over (Spec (.of K)))))) :=
    (isIso_iff_bijective _).1 inferInstance
  have hES : Function.Bijective (ES.hom.app (.op (𝟙_ (Over (Spec (.of K)))))) :=
    (isIso_iff_bijective _).1 inferInstance
  refine ⟨fun x y hxy ↦ hES.1 (hA.1 ?_), fun s ↦ ?_⟩
  · exact (hfac' x).symm.trans
      ((congrArg (fun z ↦ E.hom.app (.op (𝟙_ (Over (Spec (.of K))))) z) hxy).trans (hfac' y))
  · obtain ⟨t, ht⟩ := hA.2 (E.hom.app _ s)
    obtain ⟨x, rfl⟩ := hES.2 t
    exact ⟨x, hE.1 ((hfac' x).trans ht)⟩

end BaseChange

section Main

/-- **Rational points and `n`-torsion of the Picard group of a curve over a finite separable
extension** (Stacks Project, *Algebraic Curves*, Lemma 17.2, tag 0CDU, for every genus). For a
smooth proper geometrically connected curve `c : C ⟶ Spec K` and `(n : K) ≠ 0` there is a finite
separable extension `L/K` such that `C_L` has an `L`-rational point and `(ℤ/nℤ)^{2g}` embeds into
`Pic(C_L)`, where `g = c.genus`. -/
theorem curvePicardTorsionExtension : CurvePicardTorsionExtensionStatement.{u} := by
  intro K _ C c n hc hn
  obtain ⟨hsm, hpr, hgc⟩ := hc
  let : C.Over (Spec (.of K)) := ⟨c⟩
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h ↦ hn (by simp [h])
  have hnp : ¬ ringChar K ∣ n := fun h ↦ hn ((CharP.cast_eq_zero_iff K (ringChar K) n).2 h)
  -- `C` is a geometrically integral curve
  have : SmoothOfRelativeDimension 1 (C ↘ Spec (.of K)) := hsm
  have : IsProper (C ↘ Spec (.of K)) := hpr
  have : GeometricallyConnected (C ↘ Spec (.of K)) := hgc
  have : Smooth (C ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth 1 _
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 _
  have := GeometricallyIrreducible.of_smooth_of_geometricallyConnected (C ↘ Spec (.of K))
  have : GeometricallyIntegral (C ↘ Spec (.of K)) :=
    .of_geometricallyReduced_of_geometricallyIrreducible _
  have : ConnectedSpace C := GeometricallyConnected.connectedSpace_of_subsingleton (f := c)
  -- the Jacobian `J₀` of `C`, an abelian variety of dimension `g`
  obtain ⟨J₀, _, e, hP, hS, hG, he⟩ := exists_commGrpObj_representableBy_picardFunctorDegree
    (SeparableClosure K) C c.genus (genus_eq_arithmeticGenus (k := K) (X := C)).symm
  have : Smooth J₀.hom := hS.smooth
  have : ConnectedSpace J₀.left := GeometricallyConnected.connectedSpace J₀.hom J₀.hom.isOpenMap
  have : IsAbelianVariety J₀ := ⟨⟩
  have hdim : IsAbelianVariety.dim J₀ = c.genus := by
    have h := topologicalKrullDim_eq_of_smoothOfRelativeDimension J₀.hom c.genus
    rw [IsAbelianVariety.topologicalKrullDim_eq] at h
    exact_mod_cast h
  -- its `n`-torsion subgroup scheme is finite étale
  let A := torsionSubgroupScheme J₀ n
  have : IsFinite A.hom := isFinite_torsionSubgroupScheme J₀ n hn0
  have : Etale A.hom := etale_torsionSubgroupScheme (ringChar K) J₀ n hn0 hnp
  have : IsAffine A.left := isAffine_of_isAffineHom A.hom
  let := A.hom.ΓAlgebra
  have := A.hom.etale_ΓAlgebra
  have := Algebra.FormallyUnramified.finite_of_free K Γ(A.left, ⊤)
  -- a closed point `x` of `C` with finite separable residue field
  obtain ⟨x, -, hxf, hxs⟩ := (c.dense_setOf_isClosed_finite_isSeparable).nonempty
  let := (c.residueFieldAlgebraMap x).toAlgebra
  let Ω := AlgebraicClosure K
  let ι₁ : C.residueField x →ₐ[K] Ω := IsAlgClosed.lift
  have : FiniteDimensional K ι₁.fieldRange :=
    LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField ι₁).toLinearEquiv
  have : Algebra.IsSeparable K ι₁.fieldRange :=
    AlgEquiv.Algebra.isSeparable (AlgEquiv.ofInjectiveField ι₁)
  -- a finite separable `L ⊆ Ω` containing `κ(x)` and the coordinates of all of `A(Ω)`
  obtain ⟨L, hL₀, _, _, hmem⟩ :=
    exists_intermediateField_forall_algHom_mem (R := Γ(A.left, ⊤)) ι₁.fieldRange
  -- the `L`-rational point of `C_L` lying over `x`
  let gL : Spec (.of L) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K L))
  let j : C.residueField x →ₐ[K] L :=
    (IntermediateField.inclusion hL₀).comp (AlgEquiv.ofInjectiveField ι₁).toAlgHom
  let σ : Spec (.of L) ⟶ pullback c gL :=
    pullback.lift (Spec.map (CommRingCat.ofHom j.toRingHom) ≫ C.fromSpecResidueField x) (𝟙 _) (by
      rw [Category.assoc, ← c.specMap_residueFieldAlgebraMap x, ← Spec.map_comp,
        Category.id_comp]
      congr 1
      ext r
      exact congrArg Subtype.val (j.commutes r))
  have hσ : σ ≫ pullback.snd c gL = 𝟙 _ := pullback.lift_snd _ _ _
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, ⟨σ, hσ⟩, ?_⟩
  -- the `n`-torsion points of `J₀` with values in `L` and in `Ω` agree
  let TL : Over (Spec (.of K)) := Over.mk gL
  let TΩ : Over (Spec (.of K)) := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))
  let v : TΩ ⟶ TL := Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap L Ω))) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1)
  have hρA : Function.Bijective fun u : TL ⟶ A ↦ v ≫ u := by
    have hcomp (u : TL ⟶ A) : A.hom.overHomEquivAlgHom Ω (v ≫ u) =
        (IsScalarTower.toAlgHom K L Ω).comp (A.hom.overHomEquivAlgHom L u) :=
      A.hom.overHomEquivAlgHom_comp v rfl u
    refine ⟨fun u₁ u₂ h ↦ (A.hom.overHomEquivAlgHom L).injective (AlgHom.ext fun r ↦ ?_),
      fun w ↦ ?_⟩
    · have h' := congrArg (A.hom.overHomEquivAlgHom Ω) h
      simp only [hcomp] at h'
      exact Subtype.ext (DFunLike.congr_fun h' r)
    · let φ := A.hom.overHomEquivAlgHom Ω w
      let ψ : Γ(A.left, ⊤) →ₐ[K] L := φ.codRestrict L.toSubalgebra (hmem φ)
      refine ⟨(A.hom.overHomEquivAlgHom L).symm ψ, (A.hom.overHomEquivAlgHom Ω).injective ?_⟩
      simp only [hcomp, Equiv.apply_symm_apply]
      ext r
      rfl
  let pre : Additive (TL ⟶ J₀) →+ Additive (TΩ ⟶ J₀) :=
    { toFun a := .ofMul (v ≫ a.toMul)
      map_zero' := congrArg Additive.ofMul (MonObj.comp_one v)
      map_add' a b := congrArg Additive.ofMul (MonObj.comp_mul v a.toMul b.toMul) }
  let res : AddSubgroup.torsionBy (Additive (TL ⟶ J₀)) (n : ℤ) →+
      AddSubgroup.torsionBy (Additive (TΩ ⟶ J₀)) (n : ℤ) :=
    (pre.comp (AddSubgroup.torsionBy _ _).subtype).codRestrict _ fun a ↦
      AddSubgroup.apply_mem_torsionBy pre a.2
  let tL := torsionByPointsEquiv J₀ n TL
  let tΩ := torsionByPointsEquiv J₀ n TΩ
  have hkey (a : AddSubgroup.torsionBy (Additive (TL ⟶ J₀)) (n : ℤ)) :
      tΩ (res a) = v ≫ tL a := by
    rw [← cancel_mono (torsionSubgroupScheme.ι J₀ n), Category.assoc,
      torsionByPointsEquiv_comp_ι, torsionByPointsEquiv_comp_ι]
    rfl
  have hres : Function.Bijective res := by
    refine ⟨fun a b h ↦ tL.injective (hρA.1 (show v ≫ tL a = v ≫ tL b by
      rw [← hkey, ← hkey, h])), fun z ↦ ?_⟩
    obtain ⟨u, hu⟩ := hρA.2 (tΩ z)
    refine ⟨tL.symm u, tΩ.injective ?_⟩
    rw [hkey, Equiv.apply_symm_apply]
    exact hu
  let E := AddEquiv.ofBijective res hres
  obtain ⟨eΩ⟩ := IsAbelianVariety.nonempty_addEquiv_torsionBy_points (K' := Ω) J₀ (ringChar K) n
    hn0 hnp
  rw [hdim] at eΩ
  -- `Pic^0_{C/K}(L)` is the group of degree-zero classes on `C_L`
  let T : Over (Spec (.of K)) := (Over.map gL).obj (𝟙_ (Over (Spec (.of L))))
  let isoT : T ≅ TL := Over.isoMk (Iso.refl _) (by simp [T, TL])
  let G := picardSubgroupDegreeZero (C ↘ Spec (.of K)) T
  have hB := bijective_toSheafify_overMap (C := C) (K := L) σ hσ
  let Φ : G ≃ (picardFunctorDegree (C ↘ Spec (.of K)) 0).obj.obj (.op T) := Equiv.ofBijective _ hB
  obtain ⟨ψ, -⟩ := exists_mulEquiv_of_isPicardZeroMul (C ↘ Spec (.of K)) e he Subtype.val
    (fun _ _ ↦ rfl) Φ (fun g ↦ ⟨g.2, rfl⟩)
  let pre2 : (TL ⟶ J₀) →* (T ⟶ J₀) := MonoidHom.mk' (fun a ↦ isoT.hom ≫ a) (MonObj.comp_mul _)
  let eP : pullback c gL ≅ pullback (C ↘ Spec (.of K)) T.hom :=
    pullback.congrHom rfl (by simp [T])
  refine ⟨(Pic.mapHom eP.hom).comp (G.subtype.comp (ψ.symm.toMonoidHom.comp (pre2.comp
    ((AddMonoidHom.toMultiplicativeLeft (AddSubgroup.torsionBy _ _).subtype).comp
    (E.symm.toMultiplicative.toMonoidHom.comp eΩ.symm.toMultiplicative.toMonoidHom))))), ?_⟩
  have hP : Function.Injective (Pic.mapHom eP.hom) := fun a b h ↦ by
    have h' := congrArg (Pic.map eP.inv) h
    simp only [Pic.mapHom_apply] at h'
    rwa [← Pic.map_comp, ← Pic.map_comp, Iso.inv_hom_id, Pic.map_id, Pic.map_id] at h'
  have hpre2 : Function.Injective pre2 := fun a b h ↦ (cancel_epi isoT.hom).1 h
  have hsub : Function.Injective (AddMonoidHom.toMultiplicativeLeft
      (AddSubgroup.torsionBy (Additive (TL ⟶ J₀)) (n : ℤ)).subtype) := fun a b h ↦ Subtype.ext h
  exact hP.comp (G.subtype_injective.comp (ψ.symm.injective.comp (hpre2.comp (hsub.comp
    (E.symm.toMultiplicative.injective.comp eΩ.symm.toMultiplicative.injective)))))

end Main

end Langlands.AbelianScheme.CurvePicardTorsionExtension
