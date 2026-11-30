import Langlands.AbelianScheme.CommutativeChevalleyTateRankStatement
import Langlands.AbelianScheme.Tate.PrimeAdicExactness
import Langlands.AbelianScheme.Tate.GeometricPrimeAdicRankProof
import Langlands.GroupScheme.Nilpotent.PerfectFieldProductProof
import Langlands.GroupScheme.Torus.SeparablyClosedSplitting
import Langlands.GroupScheme.Torus.SplitReductiveProof
import Langlands.GroupScheme.Unipotent.PowerBijectiveProof
import Langlands.GroupScheme.SmoothConnectedZeroDimensional
import Langlands.GroupScheme.HomogeneousQuotientDimension
import Langlands.GroupScheme.Lie.SplitTorusCoordinates
import Langlands.GroupScheme.Rational.FppfQuotientAction
import Langlands.GroupScheme.Rational.PositiveCharacteristicTorusPower

/-! # Proof of the rank bound for the Tate module of a commutative algebraic group -/

set_option maxHeartbeats 800000

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.AbelianScheme

namespace CommutativeChevalleyTateRank

open GroupScheme

/-- Smoothness of a given relative dimension transfers along isomorphisms over the base. -/
theorem smoothOfRelativeDimension_of_iso {S : Scheme.{u}} {X Y : Over S} (e : X ≅ Y)
    {d : ℕ} (h : SmoothOfRelativeDimension d Y.hom) : SmoothOfRelativeDimension d X.hom := by
  have hw : e.hom.left ≫ Y.hom = X.hom := Over.w e.hom
  rw [← hw]
  have : SmoothOfRelativeDimension d Y.hom := h
  have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget S).mapIso e).hom)
  simpa using (inferInstance : SmoothOfRelativeDimension (0 + d) (e.hom.left ≫ Y.hom))

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- Over an algebraically closed field, a unipotent group has no nontrivial rational point of
order prime to the characteristic. This is the case `k = k̄` of Milne 2017, Lemma 15.2. -/
theorem unipotent_point_eq_one (U : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom U.X.hom] [LocallyOfFiniteType U.X.hom] (hU : IsUnipotent U) (e : ℕ)
    (he : (e : k) ≠ 0) (z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ U.X) (hz : z ^ e = 1) :
    z = 1 := by
  let b : Over.mk (toAlgebraicClosure k) ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k))) :=
    Over.homMk (toAlgebraicClosure k) (Category.comp_id _)
  have hbij : Function.Bijective (algebraMap k (AlgebraicClosure k)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  have : IsIso (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))) :=
    (RingEquiv.ofBijective _ hbij).toCommRingCatIso.isIso_hom
  have : Epi b.left := inferInstanceAs (Epi (toAlgebraicClosure k))
  have : Epi b := Over.epi_of_epi_left b
  have he' : ((e : ℤ) : k) ≠ 0 := by rwa [Int.cast_natCast]
  have hinj := (unipotentPowerBijective k U hU e he').1
  have hbz : b ≫ z = b ≫ 1 := by
    apply hinj
    change (b ≫ z) ^ (e : ℤ) = (b ≫ 1) ^ (e : ℤ)
    rw [zpow_natCast, zpow_natCast, ← MonObj.comp_pow, ← MonObj.comp_pow, hz, one_pow]
  exact (cancel_epi b).mp hbz

/-- Let `K ≅ U × T` with `U` unipotent and `T ≅ 𝔾_m^I` split. A rational point of `K` of order
`N` prime to the characteristic whose `𝔾_m`-coordinates on the torus factor are all trivial is
trivial. -/
theorem point_eq_one_of_coordinates {K U T : GroupScheme (Spec (CommRingCat.of k))}
    {I : Type u} [Finite I] [IsAffineHom U.X.hom] [LocallyOfFiniteType U.X.hom]
    (hU : IsUnipotent U) (e : K ≅ U ⊗ T) (e' : T ≅ splitTorus (Spec (CommRingCat.of k)) I)
    (N : ℕ) (hN : (N : k) ≠ 0) (s : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ K.X)
    (hs : s ^ N = 1)
    (h : ∀ i, s ≫ ((e.hom ≫ snd U T ≫ e'.hom) ≫
      Pi.π (fun _ : I => (Gm (Spec (CommRingCat.of k))).toGrp) i).hom.hom = 1) :
    s = 1 := by
  have ht : s ≫ (e.hom ≫ snd U T ≫ e'.hom).hom.hom = 1 := by
    apply (splitTorus.pointsEquiv I _).injective
    funext i
    rw [map_one, splitTorus.pointsEquiv_apply, Category.assoc, ← Grp.comp_hom_hom, h i]
    exact map_one _
  have hsnd : s ≫ (e.hom ≫ snd U T).hom.hom = 1 := by
    have h1 : e'.hom.hom.hom ≫ e'.inv.hom.hom = 𝟙 _ := by
      rw [← Grp.comp_hom_hom, Iso.hom_inv_id]
      rfl
    calc s ≫ (e.hom ≫ snd U T).hom.hom
        = (s ≫ (e.hom ≫ snd U T ≫ e'.hom).hom.hom) ≫ e'.inv.hom.hom := by
          simp only [Grp.comp_hom_hom, Category.assoc, h1, Category.comp_id]
      _ = 1 := by rw [ht, MonObj.one_comp]
  have hfst : s ≫ (e.hom ≫ fst U T).hom.hom = 1 := by
    have hz : (s ≫ (e.hom ≫ fst U T).hom.hom) ^ N = 1 := by
      rw [← MonObj.pow_comp, hs, MonObj.one_comp]
    exact unipotent_point_eq_one U hU N hN _ hz
  have hs1 : s ≫ e.hom.hom.hom = (1 : _ ⟶ K.X) ≫ e.hom.hom.hom := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc]
      change s ≫ (e.hom ≫ fst U T).hom.hom = (1 : _ ⟶ K.X) ≫ (e.hom ≫ fst U T).hom.hom
      rw [hfst, MonObj.one_comp]
    · rw [Category.assoc, Category.assoc]
      change s ≫ (e.hom ≫ snd U T).hom.hom = (1 : _ ⟶ K.X) ≫ (e.hom ≫ snd U T).hom.hom
      rw [hsnd, MonObj.one_comp]
  have hiso : e.hom.hom.hom ≫ e.inv.hom.hom = 𝟙 _ := by
    rw [← Grp.comp_hom_hom, Iso.hom_inv_id]
    rfl
  calc s = (s ≫ e.hom.hom.hom) ≫ e.inv.hom.hom := by rw [Category.assoc, hiso, Category.comp_id]
    _ = ((1 : _ ⟶ K.X) ≫ e.hom.hom.hom) ≫ e.inv.hom.hom := by rw [hs1]
    _ = 1 := by rw [Category.assoc, hiso, Category.comp_id]

/-- Let `K ≅ U × T` with `U` unipotent and `T ≅ 𝔾_m^I` split. The rational `ℓ`-adic Tate
module of `K` is finite dimensional of dimension at most `|I|`. -/
theorem kernel_rational_bound (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0)
    {K U T : GroupScheme (Spec (CommRingCat.of k))} [IsCommMonObj K.X]
    {I : Type u} [Finite I] [IsAffineHom U.X.hom] [LocallyOfFiniteType U.X.hom]
    (hU : IsUnipotent U) (e : K ≅ U ⊗ T) (e' : T ≅ splitTorus (Spec (CommRingCat.of k)) I) :
    FiniteDimensional ℚ_[ℓ] (Langlands.GroupScheme.Tate.PrimeAdic.Rational K
      (Over.mk (𝟙 _)) ℓ) ∧
      Module.finrank ℚ_[ℓ] (Langlands.GroupScheme.Tate.PrimeAdic.Rational K
        (Over.mk (𝟙 _)) ℓ) ≤ Nat.card I := by
  let fam : ∀ _ : I, K ⟶ (Gm (Spec (CommRingCat.of k))).toGrp := fun i =>
    (e.hom ≫ snd U T ≫ e'.hom) ≫ Pi.π (fun _ : I => (Gm (Spec (CommRingCat.of k))).toGrp) i
  have hinj := Langlands.GroupScheme.Tate.PrimeAdic.map_pi_injective ℓ (Over.mk (𝟙 _)) fam
    (fun n s hs h => point_eq_one_of_coordinates hU e e' (ℓ ^ n)
      (by rw [Nat.cast_pow]; exact pow_ne_zero _ hℓ) s hs h)
  obtain ⟨eg⟩ := Langlands.GroupScheme.Tate.PrimeAdic.nonempty_gm_integralEquiv ℓ k hℓ
  let Ψ := (LinearEquiv.piCongrRight fun _ : I => eg).toLinearMap ∘ₗ
    LinearMap.pi (fun i => Langlands.GroupScheme.Tate.PrimeAdic.map (Over.mk (𝟙 _)) ℓ (fam i))
  have hΨ : Function.Injective Ψ := fun x y hxy =>
    hinj ((LinearEquiv.piCongrRight fun _ : I => eg).injective hxy)
  have := Langlands.GroupScheme.Tate.PrimeAdic.padic_flat ℓ
  obtain ⟨hfin, hcard⟩ := Langlands.GroupScheme.Tate.PrimeAdic.finrank_baseChange_pi ℓ I
  obtain ⟨h1, h2⟩ :=
    Langlands.GroupScheme.Tate.PrimeAdic.finiteDimensional_baseChange_of_injective
      (K := ℚ_[ℓ]) hΨ
  exact ⟨h1, h2.trans hcard.le⟩

end CommutativeChevalleyTateRank

open CommutativeChevalleyTateRank in
/-- SGA 7 I, Exposé IX, (2.1.8)–(2.1.11): for a Chevalley decomposition `0 → K → G → B → 0`
of a smooth connected commutative group over an algebraically closed field, the rational
`ℓ`-adic Tate module of `G` has dimension at most `dim G + dim B`, with equality only when
the kernel `K` is a torus. -/
theorem commutativeChevalleyTateRank : CommutativeChevalleyTateRankStatement.{u} := by
  intro k _ _ ℓ _ hℓ G n hn hqc hconn B a ha q hqsm hqsurj hKsm hKaff hKconn
  -- The kernel is a product of a unipotent group and a split torus.
  obtain ⟨U, T, hUsm, hUaff, hUconn, hU, hT, ⟨e⟩⟩ :=
    (GroupScheme.nilpotentPerfectFieldProduct k (CommGroupScheme.kernel q).toGrp hKsm hKaff
      hKconn).mp (GroupScheme.isNilpotentGroupScheme_of_isCommMonObj _)
  obtain ⟨I, hI, ⟨e'⟩⟩ := GroupScheme.toriAreSplit_of_isSepClosed k T hT
  have : IsAffineHom U.X.hom := hUaff
  have : Smooth U.X.hom := hUsm
  have : ConnectedSpace U.X.left := hUconn
  -- Tate modules.
  obtain ⟨hKfin, hKle⟩ := kernel_rational_bound ℓ hℓ hU e e'
  have hunit : IsUnit (ℓ : Γ(Spec (CommRingCat.of k), ⊤)) := by
    let φ := (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv
    rw [← isUnit_map_iff φ, map_natCast]
    exact hℓ.isUnit
  obtain ⟨-, hBfin, hBrank⟩ := Tate.PrimeAdic.geometricPrimeAdicRank _ B a ha ℓ hunit k (𝟙 _)
  have := Langlands.GroupScheme.Tate.PrimeAdic.padic_flat ℓ
  have : FiniteDimensional ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] Langlands.GroupScheme.Tate.PrimeAdic.Integral
      (GroupScheme.kernel (CommGroupScheme.groupHom q)) (Over.mk (𝟙 _)) ℓ) := hKfin
  have : FiniteDimensional ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] Langlands.GroupScheme.Tate.PrimeAdic.Integral
      B.toGrp (Over.mk (𝟙 _)) ℓ) := hBfin
  obtain ⟨hGfin, hGle⟩ :=
    Langlands.GroupScheme.Tate.PrimeAdic.finiteDimensional_baseChange_of_exact (K := ℚ_[ℓ])
      (Langlands.GroupScheme.Tate.PrimeAdic.map_kernelι_exact ℓ (Over.mk (𝟙 _))
        (CommGroupScheme.groupHom q))
  -- Relative dimensions.
  obtain ⟨d, hd⟩ := Langlands.AlgebraicGeometry.smoothConnectedRelativeDimension _ _
    (CommGroupScheme.hom q) hqsm hconn
  have hGd : SmoothOfRelativeDimension (d + a) G.X.hom := by
    have : SmoothOfRelativeDimension d (CommGroupScheme.hom q) := hd
    have : SmoothOfRelativeDimension a B.X.hom := ha
    rw [← Over.w (CommGroupScheme.groupHom q).hom.hom]
    infer_instance
  have hnd : n = d + a := GroupScheme.RelativeRoot.relativeDimension_eq G.X.hom hn hGd
  have hKd : SmoothOfRelativeDimension d (CommGroupScheme.kernel q).X.hom :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension d)
      (GroupScheme.kernel_isPullback_scheme (CommGroupScheme.groupHom q)) hd
  obtain ⟨u', hu⟩ := Langlands.AlgebraicGeometry.smoothConnectedRelativeDimension _ _
    U.X.hom hUsm hUconn
  have hIsplit := GroupScheme.isSplitTorus_splitTorus (S := Spec (CommRingCat.of k)) I
  obtain ⟨r, hr⟩ := Langlands.AlgebraicGeometry.smoothConnectedRelativeDimension _ _
    (GroupScheme.splitTorus (Spec (CommRingCat.of k)) I).X.hom hIsplit.smooth
    hIsplit.connectedSpace
  have hrI : r = Nat.card I := by
    have := GroupScheme.isAffineHom_splitTorus (Spec (CommRingCat.of k)) I
    rw [← GroupScheme.Lie.dimension_eq_of_smoothOfRelativeDimension _ hr]
    exact GroupScheme.splitTorus.finrank_lieKernel I k
  have hTr : SmoothOfRelativeDimension r T.X.hom :=
    smoothOfRelativeDimension_of_iso ((Grp.forget _).mapIso e') hr
  have hUT : SmoothOfRelativeDimension (r + u') (U ⊗ T).X.hom := by
    have : SmoothOfRelativeDimension r T.X.hom := hTr
    have : SmoothOfRelativeDimension u' U.X.hom := hu
    change SmoothOfRelativeDimension (r + u') (pullback.fst U.X.hom T.X.hom ≫ U.X.hom)
    infer_instance
  have hKru : SmoothOfRelativeDimension (r + u') (CommGroupScheme.kernel q).X.hom :=
    smoothOfRelativeDimension_of_iso ((Grp.forget _).mapIso e) hUT
  have hdru : d = r + u' := GroupScheme.RelativeRoot.relativeDimension_eq _ hKd hKru
  -- Conclusion.
  have hG1 : Module.finrank ℚ_[ℓ]
        (GroupScheme.Tate.PrimeAdic.Rational G.toGrp (Over.mk (𝟙 _)) ℓ) ≤
      Module.finrank ℚ_[ℓ] (GroupScheme.Tate.PrimeAdic.Rational
          (CommGroupScheme.kernel q).toGrp (Over.mk (𝟙 _)) ℓ) +
        Module.finrank ℚ_[ℓ] (Tate.PrimeAdic.RationalAt B ℓ (𝟙 _)) := hGle
  refine ⟨hGfin, by omega, fun heq => ?_⟩
  have hu0 : u' = 0 := by omega
  subst hu0
  have h0 : (𝟙 U : U ⟶ U) = 0 :=
    GroupScheme.eq_zero_of_smoothOfRelativeDimension_zero_over_field (𝟙 U) hu
  let φ : U ⊗ T ≅ T :=
    { hom := snd U T
      inv := lift 0 (𝟙 T)
      hom_inv_id := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, lift_fst, comp_zero, Category.id_comp,
            ← Category.comp_id (fst U T), h0, comp_zero]
        · rw [Category.assoc, lift_snd, Category.comp_id, Category.id_comp]
      inv_hom_id := lift_snd _ _ }
  exact (GroupScheme.IsSplitTorus.of_iso (e ≪≫ φ ≪≫ e')
    (GroupScheme.isSplitTorus_splitTorus I)).isTorus

end Langlands.AbelianScheme
