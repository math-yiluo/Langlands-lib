import Langlands.Ngo.Local.CameralNaturality
import Langlands.Ngo.Local.MonodromyProof
import Langlands.Ngo.Local.CameralCentreProof
import Langlands.Ngo.Local.CameralTransportProof

/-! # Naturality of cameral classes on the fixed Weil group -/

noncomputable section

namespace Langlands.Ngo.Local

open scoped TensorProduct
open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum
open GroupScheme CommutativeAlgebra.NormalizedCover Langlands.LocalField.TameLaurent
open Multiplicative Representation

universe u v r t g

variable {K : Type u} {L : Type r} [Field K] [Field L] [IsAlgClosed K]
    [Algebra (LaurentSeries K) L] [Algebra (PowerSeries K) L]
    [IsScalarTower (PowerSeries K) (LaurentSeries K) L] [FiniteDimensional (LaurentSeries K) L]
    (D : BasedDatum.{v,u,u}) {I : Type t} [Group I]
    (θ : I →* (L ≃ₐ[LaurentSeries K] L)) (π : I →* D.datum.weylGroup)
    {C : Type u} [CommRing C] [Algebra (PowerSeries K) C]
    (ρ : D.datum.weylGroup →* (C →ₐ[PowerSeries K] C))
    (y : LaurentSeries K ⊗[PowerSeries K] C →ₐ[LaurentSeries K] L)

local notation "Pts" => FixedWeil.points ρ (characterAction D.datum)
  (CommAlgCat.of (CommRingCat.of (PowerSeries K)) (LaurentSeries K))

private theorem coinvariants_change {G : Type t} [Group G] {G' : Type g} [Group G']
    {Y : Type u} [AddCommGroup Y] (α : Representation ℤ G Y) (β : Representation ℤ G' Y)
    (e : G ≃* G') (d : Y ≃ₗ[ℤ] Y) (h : ∀ i m, d (α i m) = β (e i) (d m)) :
    ∃ E : α.Coinvariants ≃+ β.Coinvariants,
      ∀ m, E (Coinvariants.mk α m) = Coinvariants.mk β (d m) := by
  let a := Coinvariants.lift α ((Coinvariants.mk β).comp d.toLinearMap) (by
    intro i
    apply LinearMap.ext
    intro m
    change Coinvariants.mk β (d (α i m)) = Coinvariants.mk β (d m)
    rw [h, Coinvariants.mk_self_apply])
  let b := Coinvariants.lift β ((Coinvariants.mk α).comp d.symm.toLinearMap) (by
    intro j
    obtain ⟨i, rfl⟩ := e.surjective j
    apply LinearMap.ext
    intro m
    obtain ⟨n, rfl⟩ := d.surjective m
    change Coinvariants.mk α (d.symm (β (e i) (d n))) = Coinvariants.mk α (d.symm (d n))
    rw [← h, d.symm_apply_apply, d.symm_apply_apply, Coinvariants.mk_self_apply])
  refine ⟨{ a.toAddMonoidHom with invFun := b, left_inv := ?_, right_inv := ?_ }, fun _ => rfl⟩
  · intro m
    obtain ⟨x, rfl⟩ := Coinvariants.mk_surjective α m
    exact congrArg (Coinvariants.mk α) (d.symm_apply_apply x)
  · intro m
    obtain ⟨x, rfl⟩ := Coinvariants.mk_surjective β m
    exact congrArg (Coinvariants.mk β) (d.apply_symm_apply x)

local notation "degL" => Module.finrank (LaurentSeries K) L

private theorem cameral_frobenius
    (hπ : ∀ i j, θ i = θ j → π i = π j)
    (hgen : ∃ (c : Coordinates K L) (ζ : Kˣ) (g : I),
      IsPrimitiveRoot (ζ : K) degL ∧ IsGenerator c ζ (θ g)) :
    CameralFrobenius.{u,v,r,t,g} D θ π ρ y := by
  intro Γ _ J _ e F τ hτ k H hH b hi hb hQ S hS f j hf A
  obtain ⟨E, hE⟩ := coinvariants_change (cocharacterRep D π) (τ.comp J.subtype) e
    (LinearEquiv.refl ℤ D.Y) (fun i m => (hτ i m).symm)
  obtain ⟨B, Z, M, _, hB, hZ, hM, hj, hz, _, h⟩ :=
    cameralTransport.{v,v,u,t,t,r,r}.2 D D θ π θ π rfl hπ hπ hgen hgen
      k H hH b (τ F) hi hb hQ j j hf.2 hf.2
  have hA (m : (cocharacterRep D π).Coinvariants) :
      ofAdd (E (M m)) = A (ofAdd (E m)) := by
    obtain ⟨n, rfl⟩ := Coinvariants.mk_surjective (cocharacterRep D π) m
    rw [hM, hE, hE]
    rfl
  refine ⟨E.toMultiplicative, B, Z, fun m => congrArg ofAdd (hE m), hB, hZ, ?_, ?_, ?_⟩
  · intro p
    rw [h _ _ _ _ (hf.1 p) (hf.1 (S p)) (hS p)]
    exact hA _
  · intro χ
    rw [hj]
    exact hA _
  · intro z
    change ofAdd (E (centreToCoinvariants D π j (mapDiagonalComponents k Z z)).toAdd) = _
    rw [hz]
    exact hA _

omit [IsAlgClosed K] [Algebra (PowerSeries K) L]
    [IsScalarTower (PowerSeries K) (LaurentSeries K) L] [FiniteDimensional (LaurentSeries K) L] in
private theorem cameral_translate_eval (w : D.datum.weylGroup) (p : Pts) :
    weilGenericEval ρ (characterAction D.datum) (y.comp (genericAction (LaurentSeries K) ρ w)) p =
      (Units.map (RingHom.id L).toMonoidHom).comp
        ((weilGenericEval ρ (characterAction D.datum) y p).comp
          w.val.weightMap.toAddMonoidHom.toMultiplicative) := by
  apply MonoidHom.ext
  intro m
  apply Units.ext
  let F := LaurentSeries K
  let R := PowerSeries K
  change y (genericAction F ρ w (Algebra.TensorProduct.comm R C F (p.val m : C ⊗[R] F))) =
    y (Algebra.TensorProduct.comm R C F
      (p.val (ofAdd (characterAction D.datum w m.toAdd)) : C ⊗[R] F))
  rw [p.property w m.toAdd]
  apply congrArg y
  change genericAction F ρ w (Algebra.TensorProduct.comm R C F (p.val m : C ⊗[R] F)) =
    Algebra.TensorProduct.comm R C F
      (Algebra.TensorProduct.map (ρ w) (AlgHom.id R F) (p.val m : C ⊗[R] F))
  generalize (p.val m : C ⊗[R] F) = z
  induction z using TensorProduct.inductionOn with
  | tmul c a => rfl
  | add a b ha hb => simp only [map_add, ha, hb]

variable [IsGalois (LaurentSeries K) L] [Module.Finite (PowerSeries K) C]

set_option maxHeartbeats 550000 in
private theorem cameral_formula
    (hdim : Module.finrank (LaurentSeries K) (LaurentSeries K ⊗[PowerSeries K] C) =
      Nat.card D.datum.weylGroup)
    (hinj : Function.Injective (fun w => y.comp (genericAction (LaurentSeries K) ρ w)))
    (hsur : Function.Surjective θ)
    (hy : ∀ i a, θ i (y a) = y (genericAction (LaurentSeries K) ρ (π i) a))
    (hn : Function.Injective (generic (PowerSeries K) (LaurentSeries K) C))
    (hgen : ∃ (c : Coordinates K L) (ζ : Kˣ) (g : I),
      IsPrimitiveRoot (ζ : K) degL ∧ IsGenerator c ζ (θ g)) :
    letI := discResidue K
    ∀ (r : algebra (PowerSeries K) (LaurentSeries K) C →ₐ[PowerSeries K]
        integralClosure (PowerSeries K) L) (s : integralClosure (PowerSeries K) L →ₐ[PowerSeries K] K),
    (∀ a, (r a : L) = y a) →
    (∀ a ∈ π.range, ∀ z, s (r (action (LaurentSeries K) ρ a z)) = s (r z)) →
    let b := r.comp (pullback (PowerSeries K) (LaurentSeries K) C)
    ∃ hb : ∀ a ∈ π.range, ∀ z, s (b (ρ a z)) = s (b z), CameralCentreFormula D θ π ρ y b s hb := by
  intro r s hr hs b
  have hπ (i j : I) (he : θ i = θ j) : π i = π j := by
    apply hinj
    exact AlgHom.ext fun a => (hy i a).symm.trans ((DFunLike.congr_fun he (y a)).trans (hy j a))
  have hpair (i : I) (m : D.Y) (x : D.X) :
      D.datum.flip.toPerfPair (cocharacterRep D π i m) (characterRep D π i x) =
        D.datum.flip.toPerfPair m x := by
    change D.datum.toLinearMap ((π i).val.weightEquiv x) (((π i)⁻¹).val.coweightEquiv m) =
      D.datum.toLinearMap x m
    rw [(π i).val.toLinearMap_weightEquiv]
    change D.datum.toLinearMap x (((π i)⁻¹ * π i).val.coweightEquiv m) = _
    rw [inv_mul_cancel]
    rfl
  have : Finite D.datum.weylGroup := Langlands.Ngo.finite_weylGroup D.datum
  have hq := tameWeilQuotient ρ (characterAction D.datum) y θ π (characterRep D π)
    (cocharacterRep D π) D.datum.flip.toPerfPair (fun _ _ => rfl) hpair hdim hinj hsur hy hn hgen
    r s hr hs
  have hb : ∀ a ∈ π.range, ∀ z, s (b (ρ a z)) = s (b z) := by
    intro a ha z
    exact (congrArg (fun t => s (r t)) (action_pullback (LaurentSeries K) ρ a z).symm).trans
      (hs a ha (pullback (PowerSeries K) (LaurentSeries K) C z))
  obtain ⟨f, hf, _⟩ := hq
  exact ⟨hb, cameralCentre_of_formula D θ π hπ hgen ρ y b s
    (fun z => hr (pullback (PowerSeries K) (LaurentSeries K) C z)) hb ⟨f, hf.1, hf.2.1⟩⟩

set_option maxHeartbeats 1250000 in
theorem cameralNaturality : CameralNaturalityStatement.{u,v,r,t,g} := by
  intro K L _ _ _ _ _ _ _ _ D I _ θ π C _ _ _ ρ y hdim hinj hsur hy hn hgen r s hr hs
  have hπ (i j : I) (he : θ i = θ j) : π i = π j := by
    apply hinj
    exact AlgHom.ext fun a => (hy i a).symm.trans ((DFunLike.congr_fun he (y a)).trans (hy j a))
  refine ⟨?_, ?_, cameral_frobenius D θ π ρ y hπ hgen⟩
  · obtain ⟨_, h⟩ := cameral_formula D θ π ρ y hdim hinj hsur hy hn hgen r s hr hs
    obtain ⟨f, hf, _⟩ := h.1
    obtain ⟨j, hj, _⟩ := h.2
    exact ⟨f, j, fun p c ζ i hζ hi => hf c ζ i hζ hi p, hj.1⟩
  intro w π' hw y' b'
  have hconj (i : I) : w * π' i = π i * w := by rw [hw, ← mul_assoc, mul_inv_cancel_left]
  constructor
  · let F := LaurentSeries K
    let R := PowerSeries K
    let σ := genericAction F ρ
    let δ := action F ρ
    let r' := r.comp (δ w)
    have hinj' : Function.Injective (fun a => y'.comp (σ a)) := by
      intro a b hab
      apply mul_left_cancel (a := w)
      apply hinj
      change y.comp (σ (w * a)) = y.comp (σ (w * b))
      rw [map_mul, map_mul]
      exact hab
    have hy' (i : I) (a : F ⊗[R] C) : θ i (y' a) = y' (σ (π' i) a) := by
      change θ i (y (σ w a)) = y (σ w (σ (π' i) a))
      rw [hy]
      change y (σ (π i) (σ w a)) = _
      have he := congrArg (fun g => y (σ g a)) (hconj i).symm
      simp only [map_mul] at he
      exact he
    have hr' (a : algebra R F C) : (r' a : L) = y' a := hr (δ w a)
    have hs' : ∀ a ∈ π'.range, ∀ z, s (r' (δ a z)) = s (r' z) := by
      rintro _ ⟨i, rfl⟩ z
      have he : δ w (δ (π' i) z) = δ (π i) (δ w z) := by
        have he' := congrArg (fun g => δ g z) (hconj i)
        simp only [map_mul] at he'
        exact he'
      change s (r (δ w (δ (π' i) z))) = _
      rw [he]
      exact hs (π i) ⟨i, rfl⟩ (δ w z)
    have hb' : r'.comp (pullback R F C) = b' := by
      apply AlgHom.ext
      intro z
      exact congrArg r (action_pullback F ρ w z)
    have h := cameral_formula D θ π' ρ y' hdim hinj' hsur hy' hn hgen r' s hr' hs'
    rw [hb'] at h
    exact h
  intro f j f' j' hf hf'
  have hπ' (i k : I) (he : θ i = θ k) : π' i = π' k := by rw [hw, hw, hπ i k he]
  have hid : TameBaseCompatible (RingHom.id K) (RingHom.id L) := by
    ext a
    simp only [RingHom.comp_apply, RingHom.id_apply, PowerSeries.map_id, id_eq]
  have hX (i : I) (x : D.X) : w.val.weightMap (characterRep D π' i x) =
      characterRep D π i (w.val.weightMap x) := by
    change (w * π' i).val.weightMap x = (π i * w).val.weightMap x
    rw [hconj]
  have hY (i : I) (m : D.Y) : w.val.coweightEquiv (cocharacterRep D π i m) =
      cocharacterRep D π' i (w.val.coweightEquiv m) := by
    change ((π i)⁻¹ * w).val.coweightMap m = (w * (π' i)⁻¹).val.coweightMap m
    rw [hw, mul_inv_rev, mul_inv_rev, inv_inv, mul_inv_cancel_left]
  have hZ (x : D.X) : (Q D).mkQ (w.val.weightMap x) = (Q D).mkQ x := by
    let idW := MonoidHom.id D.datum.weylGroup
    exact congrArg (restrictCentre D idW) (Coinvariants.mk_self_apply (characterRep D idW) w x)
  have hQ : Q D ≤ (Q D).comap w.val.weightMap := by
    intro x hx
    change w.val.weightMap x ∈ Q D
    exact (Submodule.Quotient.mk_eq_zero (Q D)).mp
      ((hZ x).trans ((Submodule.Quotient.mk_eq_zero (Q D)).mpr hx))
  obtain ⟨B, Z, M, _, hB, hZm, hM, hj, hz, _, h⟩ :=
    cameralTransport.{v,v,u,t,t,r,r}.2 D D θ π θ π' rfl hπ hπ' hgen hgen
      (RingHom.id K) (RingHom.id L) hid w.val.weightMap w.val.coweightMap
      (fun i => ⟨i, fun _ => rfl, hX i⟩) (fun m x => (w.val.toLinearMap_weightEquiv x m).symm)
      hQ j j' hf.2 hf'.2
  obtain ⟨E, hE⟩ := coinvariants_change (cocharacterRep D π) (cocharacterRep D π')
    (MulEquiv.refl I) w.val.coweightEquiv hY
  have he (m : (cocharacterRep D π).Coinvariants) : M m = E m := by
    obtain ⟨x, rfl⟩ := Coinvariants.mk_surjective (cocharacterRep D π) m
    exact (hM x).trans (hE x).symm
  refine ⟨B, E, hB, hE, ?_, ?_, ?_⟩
  · intro p
    exact (congrArg toAdd (h _ _ _ _ (hf.1 p) (hf'.1 p) (cameral_translate_eval D ρ y w p))).trans (he _)
  · intro χ
    exact (hj χ).trans (he _)
  · intro z
    have hZi : Z = AddMonoidHom.id _ := by
      apply AddMonoidHom.ext
      intro x
      obtain ⟨a, rfl⟩ := (Q D).mkQ_surjective x
      exact (hZm a).trans (hZ a)
    rw [hZi] at hz
    exact (hz z).trans (he _)

set_option maxHeartbeats 1350000 in
/-- For the actual arc and chosen cameral lift the splitting theorem supplies the
hypotheses of naturality. Every translated lift gives the same splitting field. -/
theorem cameralNaturalityAtPoint :
  ∀ {K : Type u} [Field K] [IsAlgClosed K] (D : BasedDatum.{v,u,u}), GoodCharacteristic K D.base →
    ∀ (a : toralInvariants K D.datum →ₐ[K] PowerSeries K)
      [Module.Finite (PowerSeries K) (cameralAlgebra a)]
      [Module.Free (PowerSeries K) (cameralAlgebra a)],
    Module.finrank (PowerSeries K) (cameralAlgebra a) = Nat.card D.datum.weylGroup →
    Function.Injective (generic (PowerSeries K) (LaurentSeries K) (cameralAlgebra a)) →
    ∀ (x : toralAlgebra K D.X →ₐ[K] GeometricClosure K)
      (h : HasFreeOrbit (LaurentSeries K) (toralAction K D.datum) x),
    let π := cameralMonodromy D.datum x h
    letI : Algebra (PowerSeries K) (monodromyField π) := inferInstance
    letI : IsScalarTower (PowerSeries K) (LaurentSeries K) (monodromyField π) := inferInstance
    letI := discResidue K
    ∀ (r : normalizedCameral a →ₐ[PowerSeries K] branchIntegers π)
      (s : branchIntegers π →ₐ[PowerSeries K] K), IsCameralBranch a x h r →
    (∀ w ∈ π.range, ∀ b, s (r (normalizedAction a w b)) = s (r b)) →
    let y := genericBranch (C := cameralAlgebra a) (F := LaurentSeries K) (L := monodromyField π) r
    let ρ := cameralAction a
    let b := r.comp (normalizationMap a)
    ∃ _ : FiniteDimensional (LaurentSeries K) (monodromyField π),
    ∃ _ : IsGalois (LaurentSeries K) (monodromyField π),
    (∃ f j, IsCameralPair D (branchGalois π) π ρ y f j) ∧
    CameralRelabelling D (branchGalois π) π ρ y b s ∧
    CameralFrobenius.{u,v,_,_,g} D (branchGalois π) π ρ y ∧
    ∀ w : D.datum.weylGroup,
      let x' := x.comp (toralAction K D.datum w)
      ∃ h' : HasFreeOrbit (LaurentSeries K) (toralAction K D.datum) x',
        let π' := cameralMonodromy D.datum x' h'
        (∀ i, π' i = w⁻¹ * π i * w) ∧ monodromyField π' = monodromyField π ∧
        ∀ f, branchValue (r (normalizedAction a w (normalizationMap a (cameralFunction a f)))) =
          x' f := by
  intro K _ _ D hg a _ _ hrank hn x h π
  have hsplit := cameralSplitting (K := K) (P := D.datum) D.base hg x h
  have hfd : FiniteDimensional (LaurentSeries K) (monodromyField π) := hsplit.choose
  have hgal : IsGalois (LaurentSeries K) (monodromyField π) := hsplit.choose_spec.choose
  have hinfo := hsplit.choose_spec.choose_spec
  intro r s hr hs y ρ b
  have hbr := hinfo.2.2 a r hr hn
  have hdim : Module.finrank (LaurentSeries K) (LaurentSeries K ⊗[PowerSeries K] cameralAlgebra a) =
      Nat.card D.datum.weylGroup := by rw [Module.finrank_baseChange, hrank]
  obtain ⟨hp, ht, hf⟩ := cameralNaturality.{u,v,_,_,g} D (branchGalois π) π ρ y hdim hbr.2.1
    hinfo.1 hbr.2.2 hn hinfo.2.1 r s hbr.1 hs
  refine ⟨hfd, hgal, hp, ht, hf, ?_⟩
  intro w x'
  refine ⟨h.comp w, monodromy_comp h w, ?_, ?_⟩
  · have hk : (cameralMonodromy D.datum x' (h.comp w)).ker = π.ker := by
      ext i
      rw [MonoidHom.mem_ker, MonoidHom.mem_ker, monodromy_comp h w]
      constructor
      · intro hi
        have h1 := congrArg (fun z => w * z * w⁻¹) hi
        simp only [← mul_assoc, mul_inv_cancel, one_mul, mul_one, mul_inv_cancel_right] at h1
        exact h1
      · intro hi
        rw [hi, mul_one, inv_mul_cancel]
    exact congrArg IntermediateField.fixedField hk
  · intro f
    rw [normalizedAction_map, cameralAction_function]
    exact hr.2.1 _

end Langlands.Ngo.Local
